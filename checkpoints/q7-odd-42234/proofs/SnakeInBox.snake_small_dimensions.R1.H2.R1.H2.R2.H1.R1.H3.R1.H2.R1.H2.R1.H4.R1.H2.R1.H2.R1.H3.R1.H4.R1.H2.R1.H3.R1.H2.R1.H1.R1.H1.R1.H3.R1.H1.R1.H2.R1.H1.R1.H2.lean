import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2477710 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 1369155862660448272) (lf 7583965261) (lf 1657386792661942320)) (node (node (lf 801725406134829203) (lf 16107233392) (lf 801725406134829203) (lf 801725406134829203)) (lf 8120639543) (lf 122610379350171) (lf 1711436586065690716)) (node (node (lf 155037179559963) (lf 131953475846196) (lf 155037179559963) (lf 155037179559963)) (lf 105015911309487) (lf 6241853473) (lf 3244301)) (node (lf 2214830105) (lf 48933166948361) (lf 1117024664621465828) (lf 3227973))) (node (node (node (lf 1188989885655154697) (lf 3473785) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1387141674337476628) (lf 12544200348022960848916) (lf 9445818464107209818288)) (node (node (lf 117108525703317) (lf 14227767313) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297269) (lf 68725718605909) (lf 1139548160517701820)) (node (node (lf 2214830107) (lf 14631256154) (lf 2214830107) (lf 2214830107)) (lf 4228259873) (lf 195720318328900) (lf 3326231)) (node (lf 127005875314855) (lf 1679437) (lf 68727060930661) (lf 3178833))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 846777897163571364) (lf 14899937430) (lf 7986798647)) (node (node (lf 10671562903) (lf 92369177608216) (lf 10671562903) (lf 10671562903)) (lf 103916399648923) (lf 139103053766813) (lf 141304358887615)) (node (node (lf 12684861589) (lf 125358553464916) (lf 12684861589) (lf 12684861589)) (lf 46734412161093) (lf 1892455) (lf 3424553)) (node (lf 101716705222823) (lf 14832771277) (lf 1135037413527748780) (lf 3277149))) (node (node (node (lf 927837191354318982) (lf 16107217008) (lf 927837191354318982) (lf 927837191354318982)) (lf 101717107859607) (lf 14564368537) (lf 2056315)) (node (node (lf 84628054252200188107194376) (lf 11274879016) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 139100906021045) (lf 12913288357382577569822) (lf 141304291885296)) (node (node (lf 10805829787) (lf 139653278580836) (lf 10805829787) (lf 10805829787)) (lf 1630279) (lf 131407143297191) (lf 3473719)) (node (lf 11879686309) (lf 14027448523) (lf 140203907735759) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 132503030833321) (lf 114912791199888) (lf 132507192107217)) (node (node (lf 46732801155093) (lf 10200743953) (lf 46732801155093) (lf 46732801155093)) (lf 3825639465) (lf 138003676356763) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 12483739702) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866527) (lf 1585318752055590944) (lf 3162383)) (node (lf 88521290481808) (lf 12101460473106039095304) (lf 1117024664621449384) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (lf 169328817643540) (lf 119311307415701) (lf 974931)) (node (node (lf 7822122132367603810436) (lf 15301640209) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101716973658265) (lf 6241820749) (lf 69826975096895)) (node (node (lf 6241394717) (lf 16644522104) (lf 6241394717) (lf 6241394717)) (lf 1441185969646010400) (lf 130307497681093) (lf 3473689)) (node (lf 1035927981128999046) (lf 5436448837) (lf 13429788193594314358860) (lf 3375445))) (node (node (node (lf 647185) (lf 1089553) (lf 647185) (lf 647185)) (lf 846777897163456660) (lf 1777753) (lf 1693419988264353848)) (node (node (lf 12282159251) (lf 10201137176) (lf 12282159251) (lf 12282159251)) (lf 9224227824150620029082) (lf 995415378645057692) (lf 140204578693311)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 1459212463857270853) (lf 196820501061702) (lf 3178801)) (node (lf 101716705222821) (lf 15906611405) (lf 7584211023) (lf 3375457))) (node (node (node (lf 401425) (lf 1105937) (lf 401425) (lf 401425)) (lf 855785096552530086) (lf 1794139) (lf 1040507)) (node (node (lf 119309428007063) (lf 126455112319016) (lf 119309428007063) (lf 119309428007063)) (lf 139100905971869) (lf 140202699612367) (lf 3350935)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 13893165251) (lf 1071984270166769830) (lf 3195197)) (node (lf 15906218149) (lf 13893198023) (lf 1144046262788341966) (lf 3457383)))) (node (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (lf 12282405043) (lf 185823505580115) (lf 141303419347177)) (node (node (lf 1243039680132513813) (lf 12080021521) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 66524279119913) (lf 1126020867820175514) (lf 139105067049149)) (node (node (lf 120407194820755) (lf 125356540198966) (lf 120407194820755) (lf 120407194820755)) (lf 1144019321196298414) (lf 15369789635) (lf 3293455)) (node (lf 125906229469349) (lf 6107553867) (lf 1630370142700273738) (lf 3424585))) (node (node (node (lf 147339658625040) (lf 3441021) (lf 147339658625040) (lf 147339658625040)) (lf 101716973740181) (lf 118761551593620) (lf 2056371)) (node (node (lf 1237015) (lf 16107044881) (lf 1237015) (lf 1237015)) (lf 833265998702641304) (lf 8389369885) (lf 14093884496544902398014)) (node (node (lf 85837127663781805736280084) (lf 14630469704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 13356277955) (lf 130307766132901) (lf 3195163)) (node (lf 162730942472200) (lf 7315497029) (lf 139104396091597) (lf 3490133))) (node (node (node (lf 1433745) (lf 12080685108) (lf 1433745) (lf 1433745)) (lf 11437512784544570728470) (lf 66526426865737) (lf 141303956185273)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 1826911) (lf 1153061709118423230)) (node (node (lf 6375612447) (lf 131956025983066) (lf 6375612447) (lf 6375612447)) (lf 125907840311491) (lf 128108608643271) (lf 3391797)) (node (lf 128105521225897) (lf 5436465223) (lf 8523735143) (lf 3490145))) (node (node (node (lf 1450129) (lf 12080701492) (lf 1450129) (lf 1450129)) (lf 855784546461073558) (lf 52232909905995) (lf 16980599003)) (node (node (lf 7969714099905612644488) (lf 139649252048936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022429847708) (lf 1144036915530023070) (lf 3514795)) (node (node (lf 14966579351) (lf 138555109113976) (lf 14966579351) (lf 14966579351)) (lf 1035941177349128326) (lf 128108608659625) (lf 3375425)) (node (lf 12819243183) (lf 16040714439) (lf 9372026984762097385646) (lf 3391851)))) (node (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 12282388627) (lf 51132995510293) (lf 132506789224625)) (node (node (lf 99516339626131) (lf 1523729) (lf 99516339626131) (lf 99516339626131)) (lf 8120639513) (lf 6241869901) (lf 139104127525053)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228358201) (lf 195720318328900) (lf 3277077)) (node (lf 1026919682362613892) (lf 120410416439491) (lf 7584194637) (lf 3162443))) (node (node (node (lf 1286277) (lf 3359103) (lf 1286277) (lf 1286277)) (lf 103916265447589) (lf 14967054487) (lf 8121147495)) (node (node (lf 152835740385303) (lf 16912449553) (lf 152835740385303) (lf 152835740385303)) (lf 1116994424494424216) (lf 121510733455565) (lf 141304358985967)) (node (node (lf 14832345243) (lf 16643981384) (lf 14832345243) (lf 14832345243)) (lf 15235342531) (lf 1062977070778040484) (lf 3522845)) (node (lf 97318121824421) (lf 13758980293) (lf 1135039063399366860) (lf 3440987))) (node (node (node (lf 1695879) (lf 14228168788) (lf 1695879) (lf 1695879)) (lf 105015777091763) (lf 5973286937) (lf 140754200363192)) (node (node (lf 84628054144109948558278664) (lf 139648178307096) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 68723570810909) (lf 8523604047) (lf 141304359002353)) (node (node (lf 4228112407) (lf 126459138850916) (lf 4228112407) (lf 4228112407)) (lf 1026932878448541828) (lf 128108608413863) (lf 3522869)) (node (lf 8560081976655523119240) (lf 6375989323) (lf 13503584177088541540430) (lf 3391845))) (node (node (node (lf 12013707411) (lf 14228185172) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 104576584825608357357895706) (lf 16846119099)) (node (node (lf 7969822190145161560200) (lf 116560312827956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341879) (lf 6376071249) (lf 3211529)) (node (lf 2214846489) (lf 48933703852103) (lf 136905372803301) (lf 3506497)) (node (lf 16040583343) (lf 5436465225) (lf 62129856716849) (lf 3285391))))) (node (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 97318524526761) (lf 7583965257) (lf 1657386792527724592)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 31339772715033) (lf 138003542139083) (lf 1711436586065690684)) (node (node (lf 87421711769747) (lf 136351522422836) (lf 87421711769747) (lf 87421711769747)) (lf 105015911309471) (lf 5973352481) (lf 3260685)) (node (lf 270365) (lf 12101460473106039095364) (lf 1080992019110461608) (lf 3342661))) (node (node (node (lf 1188989886728896521) (lf 3506553) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 169328817668149) (lf 12544200349672429617172) (lf 9445818464106941382832)) (node (node (lf 117110136316053) (lf 14228267092) (lf 117110136316053) (lf 117110136316053)) (lf 101717107875993) (lf 51133398294557) (lf 1153060608667254972)) (node (node (lf 1946378261) (lf 15302344804) (lf 1946378261) (lf 1946378261)) (lf 4094107681) (lf 130307766132963) (lf 3375385)) (node (lf 127005875364007) (lf 5167996997) (lf 62129722662989) (lf 3211601))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 846777897163571348) (lf 14497136790) (lf 2039929)) (node (node (lf 12282175639) (lf 98966247473176) (lf 12282175639) (lf 12282175639)) (lf 105015911276699) (lf 139103053717709) (lf 141304358756543)) (node (node (lf 14832345237) (lf 126458065109076) (lf 14832345237) (lf 14832345237)) (lf 55530505183301) (lf 1612353545167495238) (lf 3457321)) (node (lf 128104984289447) (lf 15906513101) (lf 1957999) (lf 3277151))) (node (node (node (lf 1187857) (lf 16644087928) (lf 1187857) (lf 1187857)) (lf 105015642841239) (lf 16711884953) (lf 8523849851)) (node (node (lf 101715094462613) (lf 116559507521576) (lf 101715094462613) (lf 101715094462613)) (lf 139100906021037) (lf 14967070927) (lf 141304291852528)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 56630151028807) (lf 1071984270166999238) (lf 3506487)) (node (lf 12685025453) (lf 14027448519) (lf 140203907735727) (lf 3359079)))) (node (node (node (node (lf 106662426886276) (lf 3359091) (lf 106662426886276) (lf 106662426886276)) (lf 797232803100295312) (lf 131955422773392) (lf 141303419363561)) (node (node (lf 46732801187861) (lf 10201735192) (lf 46732801187861) (lf 46732801187861)) (lf 3825639449) (lf 1126021967399051466) (lf 141304224768237)) (node (node (lf 120407060603027) (lf 12214403126) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833775) (lf 1585318751787155488) (lf 3211535)) (node (lf 88521156264080) (lf 12101460473106039078920) (lf 8255299693) (lf 3342663))) (node (node (node (lf 237585) (lf 3375485) (lf 237585) (lf 237585)) (lf 1387141674337476628) (lf 121510330671253) (lf 1007699)) (node (node (lf 7822230218758660702340) (lf 15302008932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614280873) (lf 8389369941) (lf 69826438225983)) (node (node (lf 4093878293) (lf 16912957564) (lf 4093878293) (lf 4093878293)) (lf 1441185969645944864) (lf 130307497681061) (lf 3490073)) (node (lf 1035927981531652230) (lf 6241787981) (lf 139104396091621) (lf 3391829))) (node (node (node (lf 647199) (lf 1187973) (lf 647199) (lf 647199)) (lf 1499191) (lf 5973385289) (lf 1693419988264353848)) (node (node (lf 12282224791) (lf 116558433779736) (lf 12282224791) (lf 12282224791)) (lf 1126004373065261210) (lf 1135028616763703452) (lf 140203773386943)) (node (node (lf 2214846491) (lf 139652204838996) (lf 2214846491) (lf 2214846491)) (lf 1459221259950293061) (lf 1612353545167495238) (lf 3211569)) (node (lf 128104984289445) (lf 8707854109071898132676) (lf 69826572574823) (lf 3408225))) (node (node (node (lf 663569) (lf 1187975) (lf 663569) (lf 663569)) (lf 855785096552530070) (lf 52233044189267) (lf 8523833435)) (node (node (lf 119307280490633) (lf 131952670539816) (lf 119307280490633) (lf 119307280490633)) (lf 851282596235411612) (lf 140202699612319) (lf 3416479)) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (lf 127007486173379) (lf 1071983720075411622) (lf 3277117)) (node (lf 15906349229) (lf 14966972619) (lf 1144046262788341934) (lf 3506535)))) (node (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (lf 12550840499) (lf 1744981) (lf 132507057856721)) (node (node (lf 86321931657363) (lf 12080783412) (lf 86321931657363) (lf 86321931657363)) (lf 66524279119897) (lf 1126021967331803290) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 1144019321196298398) (lf 15504007363) (lf 3326223)) (node (lf 125906229502117) (lf 1486237360290627659) (lf 1941613) (lf 3457353))) (node (node (node (lf 1286289) (lf 3473789) (lf 1286289) (lf 1286289)) (lf 103915996995749) (lf 120960574849172) (lf 1859763)) (node (node (lf 30238650343447) (lf 16107315312) (lf 30238650343447) (lf 30238650343447)) (lf 1116994424628740264) (lf 68725718556749) (lf 14093884496544365527102)) (node (node (lf 10805813403) (lf 15301640264) (lf 10805813403) (lf 10805813403)) (lf 13624713411) (lf 128108474179749) (lf 3277083)) (node (lf 162731479343112) (lf 7315628109) (lf 139104396091565) (lf 3539285))) (node (node (node (lf 1695889) (lf 12214902838) (lf 1695889) (lf 1695889)) (lf 1396180759429439510) (lf 48933972287513) (lf 141303956054201)) (node (node (lf 48930482233367) (lf 131951596797976) (lf 48930482233367) (lf 48930482233367)) (lf 4094074909) (lf 6376087631) (lf 1153061708313116862)) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (lf 125908377182403) (lf 128108608643239) (lf 3424565)) (node (lf 128104984289417) (lf 6376005711) (lf 7449927759) (lf 3514795))) (node (node (node (lf 1712273) (lf 12214919222) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 52232909905947) (lf 16980598971)) (node (node (lf 7969822190145161576596) (lf 100067638165556) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1135011022027194524) (lf 6376104025) (lf 3547567)) (node (node (lf 14966841503) (lf 139654620758136) (lf 14966841503) (lf 14966841503)) (lf 44535120453701) (lf 136905372803303) (lf 3408193)) (node (lf 16040468655) (lf 16040845519) (lf 1144045712428351662) (lf 3441003)))) (node (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 12550824083) (lf 12544200349672429731908) (lf 9445818464107210014928)) (node (node (lf 117108525670547) (lf 1523857) (lf 117108525670547) (lf 117108525670547)) (lf 66524279021593) (lf 8389369947) (lf 1153060609606910172)) (node (node (lf 981886983952629915) (lf 139650191573046) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228358193) (lf 23891640421) (lf 3211543)) (node (lf 1026919682631049348) (lf 113263389532354) (lf 8389501029) (lf 3195211))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (lf 103916265447573) (lf 14564253847) (lf 8121147447)) (node (node (lf 100615582834835) (lf 16912621692) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559987) (lf 139103053766869) (lf 141304358985951)) (node (node (lf 10805813397) (lf 16912449608) (lf 10805813397) (lf 10805813397)) (lf 15235375299) (lf 1044961022799544484) (lf 3522847)) (node (lf 101716168335525) (lf 14832738507) (lf 1135039063399366828) (lf 3490139))) (node (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 101717107957911) (lf 8120901657) (lf 140754200232120)) (node (node (lf 84628054252200188107210772) (lf 98967321215016) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1423205656064065564) (lf 8523603999) (lf 141304358969585)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (lf 1026937276495052932) (lf 131407143526599) (lf 3359031)) (node (lf 8560118005452542083208) (lf 7449731147) (lf 140203907735783) (lf 3424613))) (node (node (node (lf 10403111059) (lf 14630838362) (lf 10403111059) (lf 10403111059)) (lf 66524279136309) (lf 104576584816600607743361050) (lf 1144052860663316666)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 6376071201) (lf 3227913)) (node (lf 2214846489) (lf 44535120453641) (lf 132506789388457) (lf 3522881)) (node (lf 1071961176731410598) (lf 7583965263) (lf 1657386792662171728) (lf 3309935))))) (node (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 132503030849709) (lf 101553901283135817486237712) (lf 132507192107241)) (node (node (lf 29139004497941) (lf 16912539772) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136297) (lf 121510733373595) (lf 1711436586065559612)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 1585318752055656528) (lf 3293453)) (node (lf 270361) (lf 12101424440460528091144) (lf 1117020816129425576) (lf 3162439))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1387141674337476628) (lf 121510599237829) (lf 9445818463007429755056)) (node (node (lf 117110136348821) (lf 14630469649) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297257) (lf 68725718605901) (lf 2089087)) (node (node (lf 2214830101) (lf 15436562534) (lf 2214830101) (lf 2214830101)) (lf 3825606689) (lf 128108474425541) (lf 3408153)) (node (lf 819750800968704134) (lf 6241755211) (lf 68727060930637) (lf 3342673))) (node (node (node (lf 918828892453732484) (lf 3539327) (lf 918828892453732484) (lf 918828892453732484)) (lf 828761849185206420) (lf 122060287819926) (lf 206716307161176)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 855787295844221082) (lf 139103053717661) (lf 140204578824415)) (node (node (lf 14832607389) (lf 131955623329876) (lf 14832607389) (lf 14832607389)) (lf 55531042054213) (lf 196820501119079) (lf 3506473)) (node (lf 128105521160359) (lf 14832738501) (lf 7584211047) (lf 3318163))) (node (node (node (lf 139273) (lf 16912523388) (lf 139273) (lf 139273)) (lf 100617327796375) (lf 136903762026649) (lf 1024123)) (node (node (lf 119307280507029) (lf 119858042454056) (lf 119307280507029) (lf 119307280507029)) (lf 139100906021021) (lf 17114587355) (lf 141304157634800)) (node (node (lf 12819112095) (lf 136354877866086) (lf 12819112095) (lf 12819112095)) (lf 179225630408775) (lf 1071984270166999206) (lf 3522871)) (node (lf 15906250925) (lf 14966989007) (lf 140203773452495) (lf 3408231)))) (node (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (lf 1080961229026328720) (lf 131955422757008) (lf 132507192074417)) (node (node (lf 1243022086335823893) (lf 11274616849) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 8120639541) (lf 999920078253801626) (lf 141304224768221)) (node (node (lf 120409073885339) (lf 116560447045686) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833759) (lf 1585317652275527712) (lf 3244303)) (node (lf 99517413531813) (lf 1663051) (lf 7449976907) (lf 3375433))) (node (node (node (lf 630801) (lf 3391869) (lf 630801) (lf 630801)) (lf 103916265447603) (lf 120960776315076) (lf 203417839386706)) (node (node (lf 7822230220957683957892) (lf 15435874321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280857) (lf 6241820701) (lf 14093884496544902529118)) (node (node (lf 6241361941) (lf 17047175294) (lf 6241361941) (lf 6241361941)) (lf 1441185969377509408) (lf 125909316706469) (lf 3522841)) (node (lf 1384489) (lf 7315529805) (lf 132507057823949) (lf 3424597))) (node (node (node (lf 148439304486928) (lf 10201636888) (lf 148439304486928) (lf 148439304486928)) (lf 1396149973103861782) (lf 8120901717) (lf 206716306915384)) (node (node (lf 6715326495144419672198) (lf 119856968712216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1126003273486450842) (lf 1135028616763637916) (lf 1153061709118554334)) (node (node (lf 2214846487) (lf 125358956118106) (lf 2214846487) (lf 2214846487)) (lf 1459221260487196741) (lf 1612353545167495238) (lf 3309873)) (node (lf 128105521160357) (lf 1695823) (lf 62129856897103) (lf 3440993))) (node (node (node (lf 1187977) (lf 10201653272) (lf 1187977) (lf 1187977)) (lf 828762948696850582) (lf 52233044189259) (lf 1007707)) (node (node (lf 119309428007061) (lf 136350717116456) (lf 119309428007061) (lf 119309428007061)) (lf 1135011022429913260) (lf 17114587343) (lf 3449251)) (node (node (lf 14966579355) (lf 138554572243056) (lf 14966579355) (lf 14966579355)) (lf 15503777987) (lf 132506789404901) (lf 3309887)) (node (lf 1062952877965025444) (lf 16040714443) (lf 1080995317645164718) (lf 3539303)))) (node (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 12148170899) (lf 51132995624981) (lf 141303419314385)) (node (node (lf 99516071190675) (lf 12214255633) (lf 99516071190675) (lf 99516071190675)) (lf 3825541145) (lf 1810525) (lf 141304224653501)) (node (node (lf 120409073868947) (lf 131953610063926) (lf 120409073868947) (lf 120409073868947)) (lf 1144019321196232862) (lf 126459139875010) (lf 3195157)) (node (lf 810742502202318980) (lf 120410416455883) (lf 7584194661) (lf 3490121))) (node (node (node (lf 1417361) (lf 3506557) (lf 1417361) (lf 1417361)) (lf 103915996995733) (lf 990910679573102740) (lf 16779067570)) (node (node (lf 152834129723415) (lf 16643981329) (lf 152834129723415) (lf 152834129723415)) (lf 1116994424628740248) (lf 68725718556701) (lf 14093884494345342271550)) (node (node (lf 10537361557) (lf 15435874376) (lf 10537361557) (lf 10537361557)) (lf 15235326147) (lf 130307497435301) (lf 3440925)) (node (lf 1333096279248805896) (lf 100344827939109294114947140) (lf 139104127590605) (lf 3359067))) (node (node (node (lf 1302663) (lf 1523845) (lf 1302663) (lf 1302663)) (lf 11437512784544570728470) (lf 66526426865689) (lf 136904835801273)) (node (node (lf 31338296188949) (lf 136349643374616) (lf 31338296188949) (lf 31338296188949)) (lf 8389107765) (lf 8523604059) (lf 1148555359906676926)) (node (node (lf 4228112411) (lf 138553095848026) (lf 4228112411) (lf 4228112411)) (lf 125908377247941) (lf 131407277777095) (lf 3473717)) (node (lf 128105521160329) (lf 7449747535) (lf 8523735119) (lf 3539297))) (node (node (node (lf 10134659219) (lf 1523847) (lf 10134659219) (lf 10134659219)) (lf 3825655861) (lf 104576584825608357357961290) (lf 17114816731)) (node (node (lf 7969822186296669536392) (lf 12483723316) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1564735) (lf 6376104017) (lf 3383707)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 48933166964805) (lf 132506789404841) (lf 3440961)) (node (lf 12819226791) (lf 8781650092566125297862) (lf 1974385) (lf 3457387)))) (node (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (lf 837769598330101906) (lf 12544200349672429731860) (lf 9445818464107210014896)) (node (node (lf 117110136283283) (lf 589841) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974313) (lf 6241869853) (lf 1153060609606910140)) (node (node (lf 981886983952621714) (lf 1523784) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228358177) (lf 195720318328900) (lf 3227927)) (node (lf 100617059377319) (lf 119860593524939) (lf 7315693645) (lf 3440973))) (node (node (node (lf 1679493) (lf 3408255) (lf 1679493) (lf 1679493)) (lf 101716973625493) (lf 14966907031) (lf 8523800679)) (node (node (lf 10268893331) (lf 17046683665) (lf 10268893331) (lf 10268893331)) (lf 105016045559963) (lf 121510733455517) (lf 141304358985919)) (node (node (lf 12684894365) (lf 17046683720) (lf 12684894365) (lf 12684894365)) (lf 1017924579749298371) (lf 1062975421309026468) (lf 3375401)) (node (lf 92919941079177) (lf 15906480331) (lf 1080994217999302828) (lf 3539291))) (node (node (node (lf 1695903) (lf 15301910628) (lf 1695903) (lf 1695903)) (lf 105015777091751) (lf 66526426767385) (lf 136904768684216)) (node (node (lf 84628054252196339615170568) (lf 100066832859176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 103916399665325) (lf 69825364451407) (lf 141304224751857)) (node (node (lf 6375858207) (lf 136354743648356) (lf 6375858207) (lf 6375858207)) (lf 8412670172895966150788) (lf 131407143526567) (lf 3408183)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 132507192058063) (lf 3457381))) (node (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (lf 3825655849) (lf 104576584825607806998102042) (lf 2072701)) (node (node (lf 50029859676187) (lf 125356405981236) (lf 50029859676187) (lf 50029859676187)) (lf 69823216672799) (lf 6376005665) (lf 3178765)) (node (lf 270367) (lf 48933703852101) (lf 136904835899561) (lf 3547567)) (node (lf 1450033) (lf 5436448841) (lf 1657386792662171696) (lf 3375473))))) (node (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 132505178595533) (lf 141303419363565)) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136281) (lf 122610245001371) (lf 14020088513050138345532)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866543) (lf 1585318752055656480) (lf 3326221)) (node (lf 88521290514576) (lf 12101460469257547055112) (lf 1117024664621465768) (lf 3211591))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (lf 169328549208084) (lf 121510599237781) (lf 1007735)) (node (node (lf 6641530511650192507012) (lf 14630920282) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297241) (lf 68725718605853) (lf 69827243532351)) (node (node (lf 4093911069) (lf 16107651184) (lf 4093911069) (lf 4093911069)) (lf 1441185969646010416) (lf 128108474425509) (lf 3424537)) (node (lf 1035923583082487942) (lf 7315497035) (lf 68726792429645) (lf 3227987))) (node (node (node (lf 253969) (lf 1106053) (lf 253969) (lf 253969)) (lf 846776247694688404) (lf 14899789974) (lf 206716307161144)) (node (node (lf 10671546515) (lf 12483493912) (lf 10671546515) (lf 10671546515)) (lf 1126004373065261234) (lf 1135028616763703500) (lf 140204578824383)) (node (node (lf 8117414157133615939732) (lf 136353669906516) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 55531042086981) (lf 196819964190790) (lf 3522857)) (node (lf 128104447402121) (lf 15906480325) (lf 8523751535) (lf 3342687))) (node (node (node (lf 270353) (lf 17046741118) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 136354006204568) (lf 8389615707)) (node (node (lf 119307280507017) (lf 125355600674856) (lf 119307280507017) (lf 119307280507017)) (lf 139100905971885) (lf 14967070879) (lf 3219847)) (node (node (lf 14966595743) (lf 138553901154406) (lf 14966595743) (lf 14966595743)) (lf 179227241070663) (lf 1044962122311188646) (lf 3178813)) (node (lf 12684992677) (lf 16040730831) (lf 140203773452463) (lf 3424615)))) (node (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (lf 1080961228892078224) (lf 6107603027) (lf 141303419363505)) (node (node (lf 1243039678521868309) (lf 11275477032) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 31339638497305) (lf 1126021967399051418) (lf 141304224768189)) (node (node (lf 102815008776339) (lf 119858981978166) (lf 102815008776339) (lf 102815008776339)) (lf 860289795624386718) (lf 15504023779) (lf 3260687)) (node (lf 125905692598437) (lf 6107537483) (lf 909421) (lf 3408201))) (node (node (node (lf 630813) (lf 3416479) (lf 630813) (lf 630813)) (lf 101716973740197) (lf 120960776315028) (lf 2056419)) (node (node (lf 7822230220957885309060) (lf 15436226662) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 136901614182553) (lf 8389369933) (lf 14093884496544902529086)) (node (node (lf 6241624093) (lf 14227767368) (lf 6241624093) (lf 6241624093)) (lf 1441184869865881632) (lf 130307766132933) (lf 3162395)) (node (lf 162731479400489) (lf 6241755205) (lf 132507057823917) (lf 3473749))) (node (node (node (lf 1302673) (lf 11275378728) (lf 1302673) (lf 1302673)) (lf 1396180759832100919) (lf 5973385241) (lf 141303956185305)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 1126004372998078618) (lf 1135028616360984732) (lf 1153061709118554302)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (lf 117111747289283) (lf 131407277777123) (lf 3375413)) (node (lf 128104447385737) (lf 5436465227) (lf 69826572574799) (lf 3473761))) (node (node (node (lf 1319057) (lf 11275395112) (lf 1319057) (lf 1319057)) (lf 855785096552431766) (lf 51133398278219) (lf 17114833147)) (node (node (lf 6789122479188201341064) (lf 138549740404776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1135011022429913244) (lf 17114587295) (lf 3482023)) (node (node (lf 12819095703) (lf 139654083887216) (lf 12819095703) (lf 12819095703)) (lf 15503843527) (lf 136904835916005) (lf 3350935)) (node (lf 11879702695) (lf 14966972615) (lf 1144046262788145326) (lf 3359083)))) (node (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 12550856883) (lf 46734814781461) (lf 141303419314353)) (node (node (lf 117108257235091) (lf 12215001142) (lf 117108257235091) (lf 117108257235091)) (lf 8120639529) (lf 6241869909) (lf 141304224522429)) (node (node (lf 837756402579759250) (lf 136351656640566) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019320927797406) (lf 1876069) (lf 3227925)) (node (lf 1026915284316102788) (lf 120410282221763) (lf 8389533805) (lf 3539273))) (node (node (node (lf 1679505) (lf 3539325) (lf 1679505) (lf 1679505)) (lf 99517816152213) (lf 14967054535) (lf 8523817079)) (node (node (lf 152835740336151) (lf 16644186232) (lf 152835740336151) (lf 152835740336151)) (lf 1116994424628641944) (lf 105181121517887267174711324) (lf 115457101795695841518534718)) (node (node (lf 12684861595) (lf 16107044936) (lf 12684861595) (lf 12684861595)) (lf 13624729795) (lf 1062977070778040516) (lf 3490077)) (node (lf 1333096279248805896) (lf 14027432139) (lf 139104127590573) (lf 3391835))) (node (node (node (lf 1433735) (lf 1089608) (lf 1433735) (lf 1433735)) (lf 1396180759832092694) (lf 8120901705) (lf 140754200363224)) (node (node (lf 48929945329673) (lf 138548666662936) (lf 48929945329673) (lf 48929945329673)) (lf 8389107741) (lf 6376087583) (lf 141304359002361)) (node (node (lf 6375596059) (lf 139652607492186) (lf 6375596059) (lf 6375596059)) (lf 954875284410613892) (lf 131407277777063) (lf 3506485)) (node (lf 6789194545579406164104) (lf 5302214727) (lf 69826438291535) (lf 3375461))) (node (node (node (lf 10403094675) (lf 1105992) (lf 10403094675) (lf 10403094675)) (lf 31339772813353) (lf 104576584825608357357961242) (lf 17114816699)) (node (node (lf 7969822190145161576584) (lf 12080185396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228309023) (lf 6376103969) (lf 3178761)) (node (lf 1318945) (lf 40136939708425) (lf 136904835915945) (lf 3473729)) (node (lf 16040452263) (lf 1712209) (lf 62129856946225) (lf 3342701)))) (node (node (node (node (lf 1188972293469110281) (lf 3449251) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 1482805) (lf 12544182333624451366932) (lf 8892402629997261095088)) (node (node (lf 99516339658901) (lf 1187912) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974297) (lf 51133398294605) (lf 1153060609606779068)) (node (node (lf 1286173) (lf 14228602964) (lf 1286173) (lf 1286173)) (lf 4228325409) (lf 23891583044) (lf 3277079)) (node (lf 127005338443943) (lf 119860593516738) (lf 8389501005) (lf 3457357))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 103915996881045) (lf 14899937478) (lf 8523800631)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 138001528627387) (lf 139103053766861) (lf 141304358887647)) (node (node (lf 14832378013) (lf 119860995244116) (lf 14832378013) (lf 14832378013)) (lf 1613893) (lf 1062977070777794724) (lf 3408169)) (node (lf 128104447402149) (lf 14027432133) (lf 1135039063399170220) (lf 3178845))) (node (node (node (lf 1695919) (lf 15436128358) (lf 1695919) (lf 1695919)) (lf 105015777091735) (lf 16711885013) (lf 1153058409375531192)) (node (node (lf 84628054252200188107210760) (lf 12483625000) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399665309) (lf 69825364451359) (lf 141304291885304)) (node (node (lf 86441664369572614550798358) (lf 138553766936676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1026937276964839556) (lf 127008828350631) (lf 3424567)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 132507192058031) (lf 3506533))) (node (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (lf 3825655833) (lf 138003676373211) (lf 68726792364093)) (node (node (lf 155033153011739) (lf 126455917625396) (lf 155033153011739) (lf 155033153011739)) (lf 1432213954964668446) (lf 6241853521) (lf 3195149)) (node (lf 2214830105) (lf 44535120437257) (lf 136905372803241) (lf 3178821)) (node (lf 7583703081) (lf 62127843418185) (lf 13577312605488510795824) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2477710 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd41384ba3830a0cba5d0c183137326e40264b9f80e601c401b80350bb628445cec5c10c3d2e6e5758382973319a42e882f913f12e5e0be82f706592e5615581de972720645c8c6f50fc62e3e2e88544942301cc03886d914212e3640d86eb0fb22e1a5c5c5c30a892e264d8864a8dfb1bf40184b87940e227a5c2c089044d2e0e2e388b296e7134426a8b72970320c45bfc6ed0ea608925bec5971327264c40e4b7b811210725bcc3450a312dde16a822496eb0a4c3244b738916229a5b8c2f5058d290e521851896df206c5b6c6eb16d71f6428d4b698b36146a5b3c64516cb20645b1c6f516c3202c3164b5d96ba208a5afc62511652d76523841c96b70b543424b59934e192a5abc08904492d5628c8b5393261f6a5a8c345169f1464520841a969b2d245a5ca350a352d26044828f044d0bbe19983b906b90bb6177803f05d92d1e34f869d098a2a7a5a2c07d01992d0e0d081dc96830f0c1df8536962b0dbc58a4b3f878a0d5a59ec36d1676158c22385df0bba032c0304b3b86da158c2b385df03492ce61e2835c966f177c3114b35802e006c2234b338a1e14ea598c28f165f00740704b2d88be252a595c66f0ce225cc594c4d512a52c9e249848b088e01ec2608116937b13044de47ef8d0e20ac37a87ef10161644238862c964b176c2b14b2388c2110a590c66b0d612c7e4ee8644963b19ac57b4b1b907e2c6654a8644962f20143c94b158bba158a589c5930a6d2c461b0856a961f1934586ca3910352c2e0f3804496130be43574b078f62148437887de960b0ab432d4b03855a1962580ca3908452bfe3408afd945a20aa57dc82f0e7d2be651a822095ef18fc17c86b095eb27043564af383fe06da578ca0b0fad2bbe0c8857b0a711da641487688e270ba4173871287ab0f4c1ea47138b620112374c04d0dd21c4a576c4030a152bae3f1883b0f192ba63d98a5304412b9e08a8492956b2ad42114ae58f5620bc3e54ae395621e42570c33106e12b7e31e85d70d592b76268850a95b70a8432e4ad9822a0b3a56bc5ad00892b5641281b30e8f1bcc3a34ad3903e1d02568ca2d0fad2b2e0fa8314845708ac5658684959f290c5034acd89b21ad254fc5b1153d2b2e4c88752959326443d64ac78b96150a562c1a10ac92a2e10b830515152b0e550873e958313b455fc5e50d992af63568abb945a1f2255ccaa50e4929463678a510da12ade0fa8060956b1eb4559c50d15631bb43e649c1938220e2557c5730cad2ab61b0854295570a8432d4aa9954a1dca553c4d90a160f561ea86ac954b20bc3a84aa38f1e2a8641787d8953f16cc0224a9d90461cae3e9872a9537282c3e44a998ba2153254bc75b10761dc254ac6ed10391cbe413872e9527207440f8774952318ec3244a8f8d620f7c3574a8d89ca123a545c67705911cc641487309513192451786b0950f173c3564a8585c20b22541c9d50a912a061aa804494ff0844150826a94fb1d540d987438dde1d0a53dc62d14f31d3c41d880a94ef16dc0224a758bb61b3a539c36d088d29c63428a6f903629b6417882c94d71bac416868494d328b43a74a6788be1972532c45f0cb5298e2b7865c94c3117c2214a5f93521d3a52ec671091d296e37587e494b313543584a5789a2110250dca1b0e852956273844694a71bcc3ac4a5189de178c0304a4f8b561892526c81b149720bc3a882269493084414e826c948f1bc43d84a4586c2110a521c41f14831f7440287ae947f089c51ec7b10fa61d5a51dc78f147320bc3d54a378556197251ac9c90ea928ce2e5864d14631abc517c819145b20ec41c4a2b8a86282c40c4a298c02289e40e881f1001289627284469447126c3424a219042193250fc3630a8528763c98a1b900a208250cc2190015285e5098744942b15bc32b4a138de21e523c4c8170f1128462ed862293b7276c3a84a0f84220a841364a0d84ee089c2a4874f141720ec3f14a09878a0112503c3450a3d281604e842e940719b4207862c93cf0eec4f34a0188be1102068c839107e1bd4376874f0ee21d7c112832901a209423ccc799104e1dfa4ffc53b0a720f1c2d7804493fb14ec29c83c706ad27c61f889f093f7179c1f8806093f318dc35749f78b3616424fac59b1332164441589f390761fba4f8c1f900c127be36d86cc93db0a3411149eb8a22002a4f4c1af0fc620ec39e49e7877a1a6a4f2c2c1091d278e4d8898893c30c24183806093bf178436c86cc93bb1f644edc82f10352766127854513af1d844eac8050fd1274e18484ef0da927460418226939f051416449cd822a123a4e5c8210a32272637787dc938f112421f49c589d613a403049c38dd61eac20e49c18dea1ea24dfc53d0a6e15f40ca49bd897e01124ddc21b001526e638589b780621b9e37386fe936b067c0fd49b38b8a15124d8c81b135f1bac3a88222935b093c4d5c819135320ec3ad49a79032269637a87e30a89268e36b86ce93431394245499f822a002a4cec633130d266e2d0899985aa1a0a4cbc39906792656385804c93271a044c8c6ed1061263e223898d86c215224c5c0c30885262631c8646930f06842b349858abe09c24c1c215046e002c1a984309303028c218497d92f625f4140819112ff0a5c46e497d84e609044bdc281051a23ca4bcc117000201124bbc00f00ee04d408b804f0089) (ReplayFast.packedGroup 6 0x206c40e86f50dd61bb43ad87510f9a0944112831d0a0d310e22d8c42980711242308c031115329e019803709ca13342d588ab193209cc45b8593194b2dbc3234ca38566028c15b4c99806600dc27284cd0db219bc527845f0cb6195c65186051931328e22f86570c0a15cc36788af192a190444b4ca18db219bc272807300e2013c01a803317a6189431086cb0bb622bc3208639112e22dc22f857915560bac10b8635189632825f0c9a517c1328608c82ce97c31d3c3eb851f17c2327e19f8430993b00dc425822d047618d4218833506b1326632b85730af222ac32d827300e601c431086cf0b260bd464a88971932110c05882550eb61bd43eb851a9937312c31a4c99915e0d842a48c978fd21bbc3b0824e992b014c435825f04b2110c31a8c8786720dc2527c0370066293c27284c8949f315c45184d1190e293c4594c9388c6222a5c3c4631609293e45f8a4f169b01cc03886370c7e18f445b8897115e1b742b986570cb2189460f84630542164c2d5888f1116224c5a688aa949f22fc3348a4f0d5a170c2e888af191622dc642881b0dd61f64648856d170e22aa648c07300e2188c349861e991701cc03886dd16bf15cc3114a4f80e601c441c86f50fae206464288b70dba2d7c4558579149d2d7e039807100a601445af8573113e17cc1a28c8d0c412d7e5af8657175a1482643c0370066132423f88bf1146134424a8c87112e322c44f4c8f90321bd441c8c1d8cd23072645c44b19021f243e586f50dd620e43d58c8b191e22da645c6371915323e33485c70d5a18a431e841b115e0cfc1a288ab0a1e15bc31a8c1f1666084462a4c87917e228c2688669190d32362c98518991711346408c8995621912643c89f19021f2437a883915ed321622686449907113c61c4c818896100c2824c7f854e222a63ec62d0a8a296e52d880c98f726943d44c7985f22bdc63bc24f18eb20fc3afc81f0ebd31ce39f81b298e31acc637c54518db20fc635c81f0fcd31a61118c67946a281a632c843148e106a631cb630f5131865ae864a98bf192c405c8190dea202c5014c5d88a2227a62dc4550532192262cc0331096030c06480a898af00dc01984ce8de32f64378880698ab00d4425819498a7225c628c21711351d8e3e98762989f03b40748080989b093c406882f0eb9312e004851498931eac37587cb0a0d311e435884b0a26002a622c06f00da09cc14c80f71115310e14c81850c92141c558cab1103931061688684987f00745794c3d867e147a61dc2f904a930e60c2850697ab2f5407c4c37855a03e261acbaf112d30ce04180891863090c4494c2f80a2013c1708aab061d30b65d98634985716545af88b2985307fc2fe4c27868a106a612cc13140d308e2e1861e98430b441114c1f80e201b41528b42983b171c3564c1b8c3e188c36e85c0983312ec2454c1795a2146a60ac2c1022d304e5b187d6982317cc3104c0f854a09b25afc59b16be1b7445d4bb99772222c23188b71772222c23088a30106112444f8345140e1f643ee86eb0dde206c3d7841f181b18a43224c0790761d3a5fbc2d10d412ee6041844917ee2ee445d8c03180e22da605c2ab0cb1301e224845f175a228c29084ab180d3026255845f11452fd658f851a979b0a643264bb997ee2f34067851708922fd45dc88b718070a645ffcb6f0c992ee63378037006a00cc42586d70d3a1a7c2de8427015e02a400482150c6a2ee428a4bf5979a300c5ff8bf517f21a7a5fac03700662fd25ffcbcd17ee300c04184490ce21a7c24a842711462ffc45b8bad0a42301e520842298072fe46014c05830a2bb2601cbcd019e145c01b80350066212c5ff88b70dba16f43508427015e02a410a807718030b3444d4bff917e112431b8b1f17ee146a5fec39b09152fde5e680cf0892014c01b80331096164c2cd8595117622cc5e988bf17ee1b7445b863705320614324881d0dda1f345fc86a1092a109c264850701521344004807717f70e6c2494bf98ce6226a5fbcbcd0b26166c45d803700661a74351867117eb109c2644bf380ea111a5e9c66f0db21a725e6cbd30b3622ec5da8bcc97e319bc36c869a979b2f3445b82d101061124449829317df08845f6c7510dd62fae40d864c97d319bc34d4bd3979a22dc168808308922f4c4498293169608825e9c23f0a361f64375881b17a51a1e332868697a70a645e9864a979b033c041844900a600dc019884b08be2eb445180af015208d4004807707362fa429087dd0dde1ebc20f8423081e125425588a7179a22ea5f4c51700e601c42c9859b0b2a22ec45986dd0c4a2edc2b9869117cf145431a4be5908a2f8e19486f38de61dea5f0c2d1010609cc11d822111252f7e33b86ce932326443ed4bdd854208441204bdb880617ea5ecc4030c052f5e31c864497ab09cc3244bd38c9a2f4631d88970c7222bc1398297111e01c403681a103ad2f3e24a8432978b19945e24bcd8ce212425e5c519179312545e3c33f08652f162cd8682978708540054bc18b3a0d1c28c4bbf8ae61b7432c4bbd8eb62eee41d872296bf01cc03885930b2a2d7a5dcc573173d2ede039807100a6014436e869b0c4a188433785730be52ed6170889a9767084c44d4bb18dae1a6a5d7c30511352eb622f889f068a228a5d5c67109152ea62ca8518974f05fc04280da974b)) (q (ReplayFast.packedGroup 6 0x267c31a89bb04260b0c449849305aa09d419986650d0a20b441886eb0dda1dcc40d8753065208940c28083111610c42248465152222da4cfc6f5060a225c36086770702344c4f788b70c760a0466b88bb0c6619dc24a886b1096206c375882d0cca1a04342859b05a222ac288899f0599344e45d88b30702125402980371a263456004811517f5344e6238d13115d27ae4f588aa9a2717142cb86650d0220b437587ff0bf6343e201889e8deb19dc1c080370066343c37a86d70db622ec45986d5099a344c3198d150591344e2cb84950c6a085c1098897112609d416a8a4f0d111bd668788b70dea1b6445d8677092a0b1c10b8213112e224c14082d51a2534762ca851a9a33090c1238191056d1bd668786770dea0b1a68ac1151a2a18d237ac8b7043619dc1c086d51a1e013c0198d190d261bd408c82ca8deb084c4498217112e09ec31d886b109626ec31988b300a6014425d88a3089a192440d86eb0fb217b416584850dea22ac5d48345113d1bd631d844d0c92207437688010f9a206437a875b0b860e0424a8d170662227c201850d0c02111c1908d1b8162094268cc677006e00cc26784cd1176084c4498217112e09ec31d886b109626ec31988b3092a014c0288037006a17b42df86650596339c24288ab06a6345e29b85550679343e01a80330d2e343c10982f29a1f1a5c01a803305e61a5c33b8381006e00cc2668d0f0db61b5431a8ad91a2b014c0288c470bd9343e68788970d2e22ec16888b705021254689c6650d0a20b4375881b19562a42687c69711760b4433b8381092a1b5431a85c31a1e22dc37285db0cca1a1441586f50fc622bc688c6390a89343e02980510db60a84134855d0bd9343610b8d0b860a342633b82c69a0f09d4682ca4f19e1340e037806d055a11946624d018b2e17f267fc73f035d33f6376875304452bee57d882c99f71bd43ad82529883199c6204cf98cca2d6a67bc62b0d0933d640d86eb105a33ce332868099e319943424cef842e0b3a676c7e519d71bac406862c99d3172c3564ce78c8e16844c94ce598da152a671ca0b10553376027886b01c601d40664be18d0a293e41b8a5304450e06527838117c2134424a8053009e13c4240847f19b9338641c8cdf90761ff266ec8bb112e22fc3318051009e0c5c57b88390dea20ac34282d105aa224c44d8cdb84260b2266cc6430dbd335e6558648999f01bc036827304f60a1c449888b08c2331605180f8949f293c66788b718063312666cafd0d0933166668ccf116e33143234cd595fa1ab2669c45b111533361c08be1117622fc3318cc509a21254029804f1032206c37a86eb107220b4358868505ea0b446664cd18b2e1a02667c381117e2f8445d8cc5149e134424a845f197e222c667865d0cb61b84331857f111e227c00e8459052a061428387c90f961f3437a86eb0dda20e441687270d621a1406f82f505aa02c453f8892999f0e0445f8be11176198c66284d1092a014c027803500660a84179889305aa1a1441586f510721ac417a8ccd9136085c278848108fe0b22662c38117c222fc52784d1092a189c31b863f0c7a22dc44b88af08be227c65f888b1176116466285730cba0a84449818519970b54664c5070d0a331e53687ca998b22ec45984030a0a1f2c375882d0d0216844558cc38ade33063708656997f01bc03680c3186b0a9c07b4be1949e014c02784bb09e10e06527849500de01b443580370066212c27284cd17c230d465f88970702222c23080c301e2025c22180f7054e22dc31c8c95915e2f361b6800a870332fc44b88b309a20e0445b845b113e32dc3e686ed103a2f321c0c66f00a6014436b845f0cb60a944478381192a17b43674c958dae196c3378c9496d71bac2c98b6a997f18ec32088b7115e1b5c22f83810cae15dc4474c3597c222cc019803709ca133452784d1092a30d445b8c89113d32f62e285429913115c6448cb699770bd41274cb78806115c2824c3580a621ac019884b0dae117c32d8657186a223c157857d05560a942bb8cb708862b841b884310012029a65bc04f10d600dc42580cd001201d41ac8430986b117c1c08c34948b02c45224c35915e1b5c32d8273116619bc65d86cf03fe32dc61a4cbb80a601442f64c9d842e0b1a1c0c6d708be195c45984d10ade0e0263fc5bd0d391bbe0418c9e8703227c20188ab0dae196c33781ff19721ffc40088030dd61bb437787510fb21d043e785090a0a0e040c28c7e870307fc455889f035a196c1398c9d11162c144498223036e0b441c08c8d0d3932e62ca8602993b227c20180cf030a1164158850d193a1f3c34e86ef0b26200c5ec46f18de21f4265bccb30dea1cf40d74cb58b8a1802659c75b0fc6093c2a28cb185ea170c3674caf813a091a650c213058d300e037806d04e60a0414c88971116030c23080f697c300cc01b84e5099a293c03980710db2300c5e986250c4232842e185db17c222ba656c0c316452f8665688b708be15e432d8be1115532b664c8cab88ae227a654c9a70c8d32664d38644980700cc01b84e5099a164c2d588ab193222dc6018639115e28442ba889f111e115c653c29717fd300e5278033006e139426685930b5622ac64c88b71806134424a806f00da329c621888b01ee03e405880c30106028c44b8893113e0a0422b86491032) (q (ReplayFast.packedGroup 6 0x34944c1884b10d600dc21f844101ae35b445740d78702349406b88b70ea222cc21f8361180618e44c48821100a1fa465e47519306035c45b8d851a4a229c1c0884b006e354c6ca88bf0c6e135421f844106da0d6444f843108ae020c322881b103a20bc40f87511a6a222c06180a3112e224c66782269b2b1b642ed8d6a9ac719ac6c84d53915e358c6a94d938cda2d826c8c6451b1f28bc3564d6381ae22dc31c8d851a4a229c1c086970d1a1b6445f84d5114e19ac6b18c031aab35bc3584d5381ae22dc4578d851a4a229c1c08d53117e35ac2e18d549ae30dc400483391a4f087431a4b619a4e2d826aac0d7116e18e469283811aaa300c3234d538c7219ac26a85d10d5a20fc40f87e71aa530be40e881f107e301e2e886ac8e830b8418740d79b0a260c6928381006a00cc6b880d7117e19bc368865b0cae35ac13987410bb61814457869d05a230bc1758893060a225c3208223180e32ca3a0cd6b0cde1b443a0865a9b1b19042a247419166170c17a866f115600d401b889f0b7a100c2ca869d05a21d042fd8d8b9ab21dda06bcd8517f2361445384d50cd635c44c18d25092a035c4598c7f155e22bc31e8d6698ff170c64588398ba222ba3bdc0b11401035e45384d50cd631fc16880d7112e0be457b883910761dc432d874184e60ca4193818503fe222c157888e81af2aac32d889304e60a9c152888b111e06140ff832f0eea1dec40f877d0e821d4c3ea81b70442035c2834c7f8bea00d401b8c7e9ae336144c188ab1a4a229c1c08033109600dc34b868d0dae1b7445f88b30cd613545008d631ae210fc1b08d8b115e0db41ac843100ea038c66e82a1014d362e31e8ac718da1ac26c4c4d51839361e63686ac9ae3212c4358a011ac610fc32e8d870c7a18fc457889706da35c26c3c361114e135433586b1107e210440f88050fce200c56388af0aee227c44781ff0b2a2f626c2c033006e13326c1ca950c9936063408d7f906235f640f87db0a3535b61b683591ad935ee537864c9af3166c3404983806600dc4c184cc9aef00740d94d75836600744454d7385a229c26b8c0c900151e4e4028793070d35a62b785649a6311743264b598dda226a559c5cb1165260e69288a707022d644c188b71a621a5c3468d69156622cc648857b0db2227c44788bf08ae135414b866b0c9a207440f883f1ac61ac2559cd691566227a6b7ca2f0c8d35b62188075001535a6698868d130622dc5ac8d25070218dc31d8639117e225c45786d50a1e110413186349567260c45b8d310d1a2d646928381006600dc24a8d690992115c60186d50882193455982f501622064445883b01861d6c12888969ad3260c2fa86e31a61358e17a804f00660be444b889b042e0b2408c807b088134c64c188b716b2229c1c084951ac634c4459889f1ad622fc26a8c889a6301cc0388d309ac718dc6b588be93072d6445383811aae22cc33689830ade15f444f88af111e17142018d631ad622fc31e8d689ad719bc3664d698ade22bc45f84d51acf31bc3564d65903e1f9c2a24d638dae22fc31e84d50d5a07fc4208d618c023566402880293072d646928381006a00cc425886b006e197432b868d0d2613246ac8d610a1e159429c86350376260c0ca4d6190d6014c570843e9ab321ac02985370a1e14441b8843e9a73100c1c14b599a4a2d6469c88b700a2014c2f785ed0dae285269ccb591aba22cc2e18033006e35642c984c9113e115c20185fb1002207c40e8d389abb0144029850f0bd935665ac88b30b86229c6ac8d5d117d357e3228b0d0835357631b866b092a1354356883910761f246adccb7113d356669283811ab222bc6ad85370aaa10fa6adcd250cde00dc01983810992212c43583530c6a110403e800a9ab3014c5ac80510a8217b26abc5ab00e601c436e8bd58af218925acc5ab0b863494453807300e201bc0368033006e12543368b590a1e15b42ed85370c4a22fc36e88b7099218dc26a842b0d5a227c41f883908ae207c41d881d0f92141c0c28bd511152d660288053115e2d642f94d55904220143f48d538a860d8421f4b598b5601cc03886d90c4a15e445b889f08ae18e42bd888f0b860a5c5ac4d518a1e06442b8853a9a9f2ba420e4d4d8ae214da386c70d0099352e417880d1405264e4c986449a9328ac3224d4796fa29bc3224d45824603fa6a1c56d0a6d34de14c888a9a4b229c0198037099213342308d251a6e117c45b47d18fa21f4c4218c1c9a8320143f485429a7716ac5e94d379116125469b88b31a76112440e881f0f9a34fe44f8d3d880606142864d379a6e22fc33783810db234ec41088050fd2111c36683610b86176c45786390a8534ee2248d399806193269bc88b089218dc26a8b191a6b12543e68c389a4b118469288bf09aa117c45f88b70c6e222c24a8c429a672aec2834d318b561882697cc7504a13496692889a95671b6432688b3103a100c0c28ab29a5b06142838d2b95621932692c66f07023494694c6f50da1349e41d88190c953496182889705ea02c4224846108be222c45b827f0c76348e12889ab0c91348617082cc9a3f1f4c3e84d13809e21ac051809d01991bb601b80330dda1332375c6eb105a2df2668c2d105992df63328cd0933f19945be46ed91761bd4182889705ea19dc1c0849510d600dc019884b099e) (ReplayFast.packedGroup 6 0x22cc0c2876305ea097c32e82431866154444988af051618f46d780db156720fc393c81f0e4d25de6cf876514311d8e027803300a600dc3198cd9058e045a2a5c8bf0702035c37a88b70dda10fc1b08441097619c4037806d009e00d4019884b10d600dc44b863f05f2152c36e88b30ec619744bb86350aa236bc2e38ce5115d25de03e8b4501f202b4109897700161d9619b84928ec722cc45f88970c7e02c413982510eca1df44228dae8a97225c1c080d70dea22dc37684bb1146110421f83610c7e0be4058865b0cae09cc2a5855b0ade22cc44f88ab0806112c1a2838304a21d8c3ca454b84e6225c31f8361016222bc1288761100a1fa42a58c7f15651bb637686f5116e00cc01b845f099d1bb637688bb18ae224c6d5889b092a035c44b8381088202c46d9843f109621ac4dd836d066e22bc2498641058634a445f86631b6b0be46484dab81ae1bb41c084411b6610fc43580531b5602f431a8c47190d36ce33c889a99b3336431a4dab8882013c4358daa98af035c62b86f5116e0e0422086ed009e21ac6818dab819a014c01b8d1511352a5e1948a9704a1345633c8d149b431abc691c6eb107932465ad82751921335e16a8089051608aa376c6f5116e035c1c08033109600dc267845f140210fc65f80c919ae22fc37680a708620cc46d146ed81ae19d41c086f5116e10fc027803300a600dc55582110dda18d408b8cd986722fea66bc6a508be32fc028804f0066212c4358053179a335c32d865d0dc215fc1b88ae1067210c40d380a7042218d413486790629335e019884b10d6014c15080a715c210c2669c459113d28ae1c488310f23207c3c846f594561bd401980371806133a37ac9eb19b2335c4f588bf1176198c31b86f511660e04039807100a2014c24a8cd30c92206c417882d0d02164c608cd231821334e22484410186334a691c07300e2164c312856d1b61335e44b88bb006600dc6918da1099e27ac45f86370dea335c06b86631166125440d882f105a1a0444d86790b2636ac6d8c59b115536ae425886b0a1e15b431a853706a626ea6d0c8971a4627ac45f8637115e2e4c3234d23806600dc66784ce992320c43af82509457035c25d88a3089a27ac45f83811922225c51584470162368414086371a4536a63be8764945727ac37a88b30ab622fc457836101ae12ec45186371455156e06b86710702212c4358053006e0db42ad8da89923035c33886f511660e046d584471b620db450c86350ab715442ad8c909b630d844f588bf01ae12ec4518637115e28ae2e88a2b190936ae4f580c90186222c6d583611b6222bc06b84bb1146113445f86370ba20a6451586489b63035c3388c4706da286431a4dab8186035c25d864307023676233843e96b3151445749eb8dea22cc06b83810cea27ac25d86d91b2a228c36688af0b8618e44d38c8493d722ec06b86750dea22cc1c0804f006621ac0298037092a133c4f5881b104220bc402882d0fd22d642e185db115e18e42a1866506c21a0421f84470b26166c21284611156354c0668da30a2214f429b8d350af631525acc38101ae19d45ac86cc93d7300c655864c8eb7030c44b46f581ae125437a84490eb612ec23088bb11162df46a388310c6e18ec31c881f117e225c45787db103a19d468e864d11560a4c2878d3511251d6e6ce88970c76035c62b86710dea11241c08051009e014c01b875b0c8a206c41787d91b5627ac68a830e93d7212c43589ea9b571bd422480d718ae367444b863b0eb6191440e881f107e206c41787d91b5619c42fa83811b5e22fc36a8d5d1a3a22aa6d7c5c71b5b19a43574dab9b560bd406b86711a52226a6d0c2f9112d1d6e06b8c570ce2368431a838101ae111c0588d9d112e18ec62b86711146321440c883b0eb6226c109889304f6094417a8d291b570be445f4d29870234a26d0c0d718ae19c41c0884b10d6014c01b8da106da36a631a89bb17f6369e02780331b4b01fc08b4da19b3a225c31d88a3190a208440287e9115e0d8444b863b0a9136761c080d71146315c6ce88af0c72321440d882f0fb2208440287e91b4219c46cd4da3909621ac0054da1915e18e4425886b1b42111c06489eb9a3a27aa6d0c98d115d367606b8c570ce20e0402980371b3a030c223836d1b422fea50eca1d07052866425886b143136866cf8635188e045444d4d9f809e00cc10b8219022d367637a864308cd366e62886349b33198c4c94d978a1e34d26c2c00906da03342234d35842218d24c1c5a116f11bd61c086f51176260c22080c3111634d44578639092a116c6a34d3593060e0422080c9087e2f36425886b17993256425886b178618d24c1c6f51176125444b899f0c7619143238ccf18ba228a37ac38108821bd445f84950702035c25d88a3089a260c40e881f0f9a34d441088050fd2212c4358d85019210fc1b08ac71929361644b84950702035c25d88a3089a260c40e881f0f9a34d440c883b0eb60a0444b8d6d8162094a69fc07b05911bd624a838101ae12ec451844d1306207440f87cd1a6a206441d875b0ce211040588d3f0186225c140825105ea1b4437a889a9a7f34fc4454d53801201ec5fd4d3f889a34fa69bcd0f0a1934d631d8441112e030c692c89f1a7a222a4c1c44d190a193431d84410ea3225c0618d3681af00cc01b84c90702)))) (q (q (ReplayFast.packedGroup 6 0x1e541c347ab918a09f44e247958f1e1e5441787d30f561fac20d86290a8528ee4a1894f126a2344474840f068a007420d8a3b070d2ade2e185930b56181432c8273055629846ee8b35138a250c49a8ab711a12cd6486890b118a2ade1a2801d0a322a8c1c34a61922225644e2c641192e150a3d8cde315f219bc36d84e50da235ac59a85e300c205ac0b7848f0926111c25f87628eb321ac6f186db15f219bc10f875909ca1b446b58b3513c2178c030830d02de35c23acc21f10d61b6c33787b1138a001c423887d0af216ac32c86570d362f4c22f8145167e1d6417184c912f20f040ca81c90c4927166f18af90cde1b6c528886b0f62378c57c89e10eb22f4c2d5892290d7378c57c866f0db6176c6ca8aaf0ae61b3c27784370ad21f7600c8ab68f63378c36d8af90cde1ec422f86571b8a372c2bf82d11bce29844e247b19bc61b6c57c866f0fba164c34d8bd3092a0b443ac8de7138a21fc43b887b10f229841a2840f0afe196432b82a5089221cc20d86410f62280c3e988128fbb378c36d8af90cde1f746f389c51bca005c00c830510d5379e2f183070d9d37966ed89c48fbb1b6c3378dcb0eb21124231869f092a1f726f1c66f09da277a3eec91f0fba37861a2891c8fbb14643ee88050f5e106c211840f011223326edc87f10ee21ec43c8ddb10e5372e36d875917a616ac2c9866f0d3e125457c86570c0a1b342728dc5189a248a6e2cb471b77003c0098430989b146c3ee88050f5e247c48e8921175b112c546c40f184d1d6662685e30bc22be433786db0eb22a3427284bf0da22cd4030816b02de124c3b18446951b1d6434c8145151a1b6c3378af9189a17842f182d1175a010c01d81e71b76001c530887d0af225e432b8425167d36ee03084ef0da205bc50084c894c3005c00d887714c221ba5d6c759028a087c1754a79868a29024bcc5790a7d1d6636d866f15f231342f085e30cfa190c5f881eb0b5616c43028dbb0cb2195c139846312f229e43ac887d1b8925e627286d1091e05ac09b8978951b1b6c3378af9189a178410f857f0cb209cc15282af0c122eb40f586990b560bac09b8a8d14f3190c33e8dbb0bb60b446e5875912b2253446786410112280c53c82249b97190c33e8dbb0eb224425d6c69b0c4a05140f182ea8c1318245d64c4d95f219bc36d86cd0d9e13b42778c4d0cb2195c2318dcb054a0c3c0f88ddf8c3a188c2d884089b97087c6e582b0989b1b6c57c866f0d9e1b3427684ef09ca15cc2bc857f0c2631346e5c24b0616372a530c28918d2298443c4c4d85ea0b4418781f10c42164c34c8dbf1bb2377c4ac8941122225343208a0304ea31326efcddd0512374a6eec8dd11d2238447288e31bb719046eb4dd988be10ba6ebc345140614644e488108c27184c5d6c40907821a6a57cc89b0db619bc2a5869f05a22fc42c98d5711560b844498dd70c0a196432b827308be118c5d688a3111614840448af89baf355c455866f0db61b3c1828dd1912e09d46e949c580c227844e24dcb90ea24246e2c061061a271627786d08eb31b645f886050cb209cc32b859305a21d641a28dc50a311d662248bf105a2178c337885710ee232454f8089026e08944e2875912621df420784970f6610726ddc5db0bc2178c6dd866f1b962fc46df8dd10c0a375622f86569ba7371428d4dd191060184219805509de2b843688dcf82de111a6b8cd71088d37360048d269b9721645f88a9f05ca247a4e2c9c5091d372609b84909b8f21fc42f800a95872b0c0d94709904e1c226e2ca350445370e199839a9b83150c57885189b7f003c0a08a9e9b771b6436d89708e2719bc5f8869f0e2636ec54f8dbd801e004c2194dbb82820ba4217845f12051c4e47c88590e2536e637286cc9b6f26dc3c34dab950620826cfc5cb0a8934a641387090099290620d8a410a3d33661828270990f1b5c6b54c598fca315e417882d178719946bc49bb8cc61a024d2c1ff0c0525de4d287d68fb7207c19f87db0a3121ae10b82708f5b212c4358bc28ecb1a04564841a8deb207c3d646ed842e18d22adc81f0fb5152e435804f0702035c37686710dea22dc3b286350ab6111c2a5846318a22d123b2c3810dea22dc06b855b088e152c231888b08921bb425d88a30ce2013c019884b10d6014c01b84950c66354c4bb80cd0152144419d88ab0eca2c9a4bbc671088e014c01b8d531b451d965d6851f0fba20143d784230112224c15082e10485156e37a88b70a96227c22486ed10d6014c1b0876506720dc42ad850f116622ac2018bad0b2a0e0c55185188ecb0d8437680d70ce20e04425886b0c6a25dc44b87650926369c16189bb042634a41b68893115e22fc31f86f5116e152c231888b04f2035c37684bb1146022445f85d10a862eee52587e48ecb014c01b8763866e0e6a2a5c6f5116e1bb406b867107020144027884b10d6110421f854b0dae1b4432d825f061e1d8c31a82c30eca26ea3b1c6ed0dea22dc2a586d701ae19c41c0805310d61b3421f86570aaa321a2a5c0d707021bd445b843f06c2110405886ed0976228c33888bf0a9632fc064888b089e25dc31a8c470ec622bc32d8aab0c7a174413988930a8602243f181851776036a3b1c3810dea22dc06b84410a9603243768671087e25dc31a84bb114632fc445844f18b222fc05886970dba) (q (ReplayFast.packedGroup 6 0x1cde408862c88231e9c20843b58f3e0ed239ac79d0769057e39d815e82631ce409847118e6e04c2387c73502610136388804c8e0f1c3c02640318e0e00c2381c7030061398e320824e8fdf19943f74a0d8c822832068c27901a139862d08d8098f318fc63c4d178a26345a59ec00716792c9e3388b269677001c59d4aa78c6e2a9a519c6371465326e03f8c9a9ac718dc6b14d85800e36124fac66513e938a631f8e28958f18f45634ba785162e9a72fc6370c8d3976339869e9407006c5014a8584262a1272dc281152127ee00d89fa840301a410049df8cde277a202c06b0809279631889e49cb3198c4cc4e578cc627e24fbc66513ed0f0e03983c2997f118c65f4ae180362b8259fc013167d307e2bb8c1e9673004c59c4b45802e2d12205c07308150dc600d837086b7004c1ad4029802a00a24e9c67713a51036039840c881301cc20440a7801e029a055c00f015502a600780a8815b003c056420b80e2082a107c071041d06260378188804b0054012418b80de062a013c015004d27c600d89f0819b005c06641a5803206921abc01306ad02be00780ae841b01c4106418780de061a0d4c019035106ae00c81aa834f00640d3435d80260d721acc01306b10d7e009835e833700440cd41978022065a0ccc0110331065600881949c07003c7014dc38772370a3acc7950eb10bbe00982ee9cab085c64b4e53830a0a2c1944e51828a133c71cc04305e5207640e881f0b8e38e2727cce10d5d393622b892e9c970fcc1f286229c9318741f386249c8f35f471c47e78fce20fa722c3730bf5390e2878b149c83115c5fa4e3f849e31d663a8dac9c7b171c2fd4e3b903a207c71cc83f1b5938de70386449c6b176c5ef4e2d8662159a715c16d059d1fd640287f4905b20b432447f1952a19223a9c81f0ea51c2e41787f08dff198c16c85d5009a1c2c41486ff1c5a38aa416c82d103538ce0b682c89c6326c43234e2f8ce61a72716c59f00610d361a6838a85b312c416c86849c571a0c34082d9095e00c2714c2fd1c4f136c35847e7903e1f9c6b8470580621f143824e258cca388e2cb86829c43126c49f4e1f8a16200e40188050f9d385e2018e169c3b118c32d4d9f9b3e17ea691cd231839386e58985fa9c3315f432e4e178b4238562fd8e139afa2002708c5c7128937be6f7843e8fd31fa43254e0f8cc61a0a706c3610d5a134422347e9904220143f48d8c9c17126c5be4e0992861d2e2e8894a8dcf00c4373874a8f03205c3c04e0790361f6641787d91a3937b66f6864a9c0b020c1124e0380ee04d40564e0185a20b1a6ffc62f0c660b1a6fecce10bf937ee3338df989361a026fbc75d04a51c0638080309beb1254283482d905e20b43414df38b422fd26f8c5a10a35358e26a8d629bdf13443564ded99f6206269fc21b1a7d37ae268843e97232e443eb4de989ca1b526f2cb930c89378e5b687e49bbf19e41674ddd8afa19626edc7e30a89337e2fd87e399be1f8a6c3c5cb1b0e35c26ebc45b1195372e0b482ce9b8b17f46cfc68315af29b43ff45bb8b5e2b5a2dcc5b9008616ea413c6650d051c2602687090e911e1641387849ae318f46cf4cb399c6151264bc1a104d12d3e020803f0b792cd625d869f15f3123c24581eb026e279c022431382de05cc50043118626016c1884a5190621f342588685024e141a51dc18501b5280e18189f093fb1314261804493c3010402182ea90ff05cc18a486b8db6195a406c4030b8a165c2fd47b18c7236ac32347ab848a09040a080a88f2b19d433c892c8eb3255c33b89208e8327f4309c0130a750f0e1e184088c131b6c3378af910d61d643d88613002e006402a8057108e21c450786090e822f4c5a385930b56376c43e46098c261d6443886db0cde1b3c304860517a60b8443a46098cde1b6c36785c310d6184c43f801700321d644388a0f10e6190438985450fca20bc40687d915f2378c30480570f62195c22f87ab10f2164c2d58a0310f91c4e2bf8c0a8c27378c57c866f0db629446f186db15f21e542f181f11bbe15fc3ca81f10bc61b6c3378af91bc6377c30986210b2627843d8875910d628ec389885f11fe253c49a8a9f05d21a7c5a3849512862ade1a2840f156d1c4e36d866f15f2378c3ac89e10f2a178c0f8830b1bbe28ec30986210b261c4c314864111e6214c4858a9f05d21a7c5a38495121a0d1455bc44b169d1c4e36d866f15f2378c3ac87b113c21e542f181f10616377c51d86130c42164c38988f310a6242c4878a9f05d22d1c6eb890c8e271b6c57c8de313c21e542f181f11bbe28ec46f827d0f2a07c42f186db0cde2be43668de31bbe184c310859309a20bd43d887590c86093c659875d0ec220ec41788050fae1f2440687e90a92280c3898699166a216455b4b3588be371255bc593153e051434f8b47092a24bc28e8a6186ea0dcc2824a039406146452dc34512611e5657c8de30f2a018251dc5791245276632089d8938b0aac47a47ab97a61894173820a8f2b1b6c2778d6b0b8605bc500866f061a2be46f189e105ea1ec44358d710882111c224846306c22b841b883390c6a2adc5e98233045a25e432c857f0f561a6c24a87948f57233c473829514c11e5651d879511ba239447186410a86296c50147958f562cd43ca89c512192cd648589c5852a27123cac345003a) (ReplayFast.packedGroup 6 0x30d6061846318693efe3be87c89f7b3e7c6ec4fbb88be37642168f9f014e0cc424680411f730fa41cd4fa79f4e122a7dbc717011d3ed610c86349f6715b428785ab0a713ec61f784f09f5f0ffc2cc85fa9f5b00741c34fab82da0202768c5d51da13ea67cf84909f4f05b424843ab8a160eac2834fa5834615aa7d1c33f1e693e8678288d09f3f04d403b80a69f3b00747cdc36707113e6679489949f2f0ecc4db4f9586c20e227c9c7270f993e4600f83889f1f11242268f0511a93e360c283289f17224c00280070fa538862558e209f13250c2e589449f0f007406f4f8582b2053c06f4f83922e3dd446a4f819d8e023a7bfc8351efb347c2834ef7895e3bda7bbc4611eed3dee2e889649ef30fe42854f77818609ac591826f043210b419880189eeb13447834f73810637627b8c0c301e93dbe1a9842c9edb38142174f6b93b619227b4c14f0a0d3d9e2318f049e9313647a44f659202172c47f4f63810e03827b0c49505a21a7a7afc6710d3e1a742db89bc9ebb0d841c14f5b8a1e3b6c1b687409eb31d7441e82510d623d5e0588a569eab022c38086fb004206ca7a9c4631d913d4610c88049e9f3d3422384e31e6d3d361b78f369e97019403481b69d83094476080b49e930f542824f47889a19227a2c897197e222a7a1c85d0b56171c4304f418b8e256a79fc34508453cf6231884c9e773aac2fd4aa98112394c55482249e73022c1124f37800e001400c4f35803a0e2a799c50f0ada14e2798c5a3080217ea796c753152a08943248083089210ba57cc6710d3e2be434d4b358ce212ec34f869b03d636f459a8f2d0b6a011409b8141092210cc797c3eb1b853cb633884bb0d3e1a6c0f58dbd166a3cb40a0804513ce124403b8e849e5b07ac25d8dbd0ce210cc1e38359008a0ccc6e44f2b83ce0652794c4ad095226da793c4170a3d3c9658b87289e4728d41134f21868a1bd420d4f1f811228fc5bd4f1d8ade2cca78dc4a91ded3c6664088d29e2f100c22c850496f7113c5bd477b89a21dea78ac5951e27100c71e4f11915a26e2787c4591e1b0074785c18501bd3c265508aa50a3e1bbc1134f0788c23c1606184409e0705ec694877e9e0311842164eff9b1e191a77ec6fd1df7126477b4ef98186029a77bc3fd0a093bd614886489de714ec29b81e903293bc65a084089ddf07fc1934eed818609aa775c1ff10d13b862b785791dc2100c4b14ee995ca106a773c5cb157a3202772c14509913b8e24b841c9dc315bc49a4edf8ba233ac76ec83d0d593b6e287856f0ac53b660ff8bd89daf0d4c19e4ed58a1e14da769c3e308113b4628d89950b3a26da767c63304d53b362b986589d971194764c2a70cb53b1e38b87009d8b01ac033850a914f229c00380050f4d3b0e15386589d831c743864ebf99d620f275ec5930d353aee254834708353ae614b828d11b53ade75b8285052223ca75bc8db04f6237275ac66b12413ace218833108853ac624d89529d5f13b427780069d5b3a5419c84429d5710041fd89b89d533aa446e829b11893aa6143828511813a9e2cd89109d4b115c4704ea38c8a18dc31d891a9d4305b408c4e9f8936255a74ec053009e13c274dc5bb008a3a661aa853c9d2f0fbc1f5833c9d2b006c00b84429d27234c468880d11913a460c285089d1f234c4d288c09d1b18f45c74e839d063a2e2cd89609d1325bc4b48e878b8a1642742c16d022d3a0e28c89609d032ee44554e7f8b36146273ecaf7121139ee28c87ba9cf3165c2cd895a8c2700443094e77880600741c44e7592d2246c739c6410a9117c61f984f100b605c42f88555088539c6008800f048939be331892c9cd739ac736c45708b62322735c8d508b224e2734c5130ac500a603680289ccf399446e827f1181399614a827d11892ede000821c967b116c4674b3b950a13342164a858862050c2164887842a18d2442c0c904d5220e33389209103126c3d34875842a21d243ec21d002e0064137487b8082045a43cc01b003215aa43bc8c3054e23ca43ac09d10e70914121887183ce065a437c289044521b648582190ff121a60c28295065d219624d892090b714244018602908f144c59e483b8a262cea417c639190920a62a58bb6903f18f454c400b90c2002a40ac8591029204e429881290232194408480f90c6203a402c86710091fe642b87f88fa721443e947c5909a1f123ddc85d0f751ede42787b68f6b21543da47a790b61e9a40bc6731509018642580608edf21243b74015801a0052014c00d005100960068024804f0034013402180ca008200fc065003d008e032802280c3211c0304007800e0182002c00500c1002e440800a902b21e4005481390e6002a408c8850015203e441800a900b221c00547f990ee002a3e9c87100151f16436800a8f7721f400547b790de002a3dac87500151e9e43d800a8edf21a4005405780ae002a02ac0550015006e00d800a803300640054015802a002a02cc0590015005e00b800a80631dbc01847218ede1c82026c7c500991c1e3fc87068e071fe43814411902e104238ec8170e391c5e40b87168df7205c37d479b90521e6a38ac8290e291ce640f87388f3f20bc3db477d90761ed20afc77d02bd04c63be81308e5b1df439647118fa61c423cec7d30f750ed640283b48c5b2054316473b902618b239cc80f0c59))) (q (ReplayFast.packedGroup 6 0x426615d82eaa0db000c000814d101e41a6009800f089210c48368858a0cb000c000814d0c92203a5dbc59b10b92a5e001800120ca1f4c54b8815176e219c0018001029a203c31b8013001e10cc24a8dbb08920a3432487b51036206410b8a6d145a214c82c8811097641a458e87a6a0b3198c5ad4bb7a0ca18c484c9059176e18c484dc5e109da1b3284cc6310d9e1b442f185e109de01825c4cb89101d425e410909593aa3a32849ce8d1b8d42461278852952f000c000814d101e41943e98631051a2a5c16882d510221ed434e82170b2616ac429885d0c7642448368648a123000c000881b15422de43fc508f82e605b41654bb780c2379c1858bb6a0b30c241868bb6952f000400190650fa6423c0a6880f051a2a5c3e2808917dd2a5e000800320ca1f4c54b88670c6200e4007800d0c264244077905520b2061a848c631087203047a186cca11f000c000814d101e41b622887f8952f000c000814d101e0a3431b9005109a41d40018001029a203c31b800f001a0be454b84490c92206441289a90de6094419480b102ee03ba54bc00f001a03e407a817701622a5a834c013001e000c0008433097613543d34f438bc61784030414d829a41a279eca130ef12ba62b185670bbe06920a6cae91e7a213423186130ca2053442b46138072003c006907a829b416c42c8001000641b44088ae90dba002c2018f3d109a118c36b88670c662124309865d10ba09cc15782a70f6e214c0ff863f05f2281c3eb87e1154226a437987ff04a20cb4300814d0b9e3b0279ec001000641b44088ae920b62164227818501120a2c36b88670dba002c3198013007a004442b8403211e21747e5853b0b263d0c32785fb1e7a201a847d05b10b20a2c044908d90ae319e6338226a10f00ec00680112107076c0ef81ef04193cf63958d1f01b63d5c2854ae995d2196482d88590c66184c42e8657089209cc001800108c61f14044906d1022215c1a2908d21052ba6001800115d221742be87b70af2002c2b78dc70c66004401e905b1f9617142c99075177707fc320902b0a892e465dd854495d3215c82d8859068a0004001906d10223cf457488610c1215cc4338dc70c7a2e4428f4f3d84e60a2c79e865a95d3215c82d8859068a0004001906d102218c4843908b0f8a0224229908d0a32164c34d869d092a0b445748422a11b18c43ef87e1148e294c1128f610845422e2319089855e196a843c8570002000c83688110c621edc0ff8d1d0fc22a8452987ff04460b4434e859317b142163a1907f83fe06ba837cd7f133141b616a906c9e473c8c28e506da0b62164836885d20fe41ba836d06d0006416c42c84ab0c66004401e8fcb0b261ffc536868985aa1a22836d05b20d941fe83f8273051621347b8827510a53dc6007800d1ee141fe001800108c641fc3e25083940e215a840ccfd0ee941fe13c907494870d14521507d83fe35f43ba8326a0f703e407a8163030d41e6409821110a141de02e85eca0eb418440950738dd61f2a838c16b092541b63198013002214ec836857910c141be6348856a0db18cc0098003007a00040088fcb0a76164c2be885717b241ae0ff87b6a0d34194428506796c620aa832c21310a9418e318818702c241542475061842e215282fc3eb0921417642882130f69416e22f8dbaa0b30594368505781de41560b38186a0a7028c121505185a2091a575caeb0711413e17382e90089282634e869b05ce0ba45044b0b8d3a1a6c29c81451615413617182e513fa01141e3869aa0972cd425d869f0d360b8c17283c7008941262079047892e2dea822ca39083d410e16a8222a0831f942a2503f82720b3281ecf9f059d374e16a8dd2a07717ec5138646a073064429c503783fe180281ac5c70a3240ce614903195421ffa722c25105ee34a24c1c3a306910dd62d0863d0b960dd46f1854286eb1684709837487ff0a8413443758cc6172c31e83ff0d5a0f741ba86af02ba3fdc374878b07ba0d921ffc5a1182d0dd62e5863d0cc616841ba86ad107e21042ad8d591c8a14621bac3610b9618f42d084d107fe3fdc400855b152a14644c183751142191445a902f88be10fa1ffc3ff0b42384a816c9b720490ffe2e5863d0cc616842fd83ff06e614643eb89c9145a20cc35786810d06409409789b6a0571f8c2fe502989da179436a502782d20332812c3dd204705744ca502183420a940ed501f85aa0a2c67e4a81885e10c40a28a80a03b26cc4b4501b8a6214cc1e55019800e005a80bc4dd15bd4056221901387de2b82808c3551a85403e035806507162272806c4dd0d59402e2c9851aa013103c23b500780ea029a802c45501122dd44edc9db0449400e14988c0a003318c20f4b5785162d5a7ffc33106b128f651e841e9ffb2ea47fdcad118393fe66ac85fa9fef01ac034860094ef16d453b4ff58112107a7f9c5730cb93fc622c8f9c9fdf1f345288ef70df93fb624a8bf69fd70a547f4c18506593f9e2168fe586660ee41ac4fe3998e14327f0c9b702fa26527efc6fb0e013f760c2808e9fb70cbc7ecc6f30fa93f5e20083b10bf53f56207841a9fa7060c09685069fa311842174fcf897610ba7e6ca6d0eb93f2e1ab853c9f93112432e4ce58bae0d8c6728ade9f7728046ec80751f753f1e0358eaa9f8b03d407b8fc38276061a7e0c4630cb9) (q (ReplayFast.packedGroup 6 0x26c482e8039030e09d4001800117120bd487386d5101e42ac4f18dc6a0d70f742a14b8984b221344298275001e0034001800120d6094405880f10892118c5c4506b800600043af8da90eea2094193906b101e41a4324506b8006000423186090c26002c157906a936318ec320886310be42ac64340d390a609d41948259109a003c0068003000202c406989b101e126be01c818704b221344298275043e00ec001800110220bcc16a8d09135e11244d8c463101e26c472d5101936e1c6a4d7c2d504b221344298275001e0034001800101e202c4880880f0c7626bc128510185aa214c82d88590956341a87fc275149d42ae2f290aa9a130534001800105ea34243da50fd8ee629b45ad42fd85fa3b0287dc275218143e63398854a1ef053442b90f710c6195c2a88634a1ef114432450f583f20c5a879c2d504ea43c667e883e935f26bc3ae4f3985a63ce2877ca93065143b633986a0a1d70bd416387b4a1d315dc32e50058cda1cea12cc0030002096440788530c7609d422d8b75103226a41278001000643a44088259101e116c429863b16ea208c68f818505ea0be43da88670ce64014621850d09a21b4436c88570806002a802c001000643a440888530f6a19cc17a8259101e18ec13a814d092a36f442c8e01200943a6001800104b2203c22d88530c762dd440d8aa5160f09d48214a5785aa0224255844f044a1d5c3a98a47106210743158b5a84b3214c000800304b2204416a827519fa20c48518cf884b30004001825910ae439c82d8859089e02240c2885304ea2aa416887b50ce6295c34f869d092a164c87488610b5621741a28b071e7d43a620190ed0a19295e00180010dba193c329800b210e1edc0ff8b31065a1cac3bc425990a643ac36b88670c7e214c13a80010006416c42c90e721d62aa416986d710ce1b74005844f0112061487480b1016609648768a570a0d43b642982750f9a3aae3a9822684b32124794844109a23aac4ca850b15760962875c0010006439c82d8859089e02240c280cf10a609d410f90e50cb6195c42e82b10afe002c42b834508062aa455a82d10f6a125472e50e790a6053401c800300020bd417c87b510ce19cc36b86d109ca439a874c0010006416c42c844f011206144298275029a00e401e80db0e4a1c8c55289a9044a094416882f505f21ed4433867305921b5c34f86d109021322873cea1059d439632d86570afa0ac279fc4531e7d319e0448c66a1c7112c3fc4bbd81ba2ef412950e18a1a094c86fc9a90f9143765c08682a1b706942b550d98baa34a286bd0971cbd43561d8851e85fb18fc17e825102b61ac2869c63f05fa02cc12850d18b7e14fa671cce31d193c9e7938ceaa19f004c008857b0a7d4336009800f219712ec21950c989aa19ac358847705ea03ec16450c7954a2e12862cb8510b11dae381876aa18715c459950c199d642fe3ae824ea17b12cc34050bb829a0b1a85cca6f1e8d42de33b86d4a16b12ac5be50b388ae351a83bc05b20ed42965b28646a13f19041428ca8a0eb39c4428506d86f2150a82ec67710a934f632085c518f92b361f4806093cb0bd426886d4829b0004001814d20e909662e78acc829b000c000814d101e18ec82e90a5103226a41278001000609640058d3d10b242b417c8867213e18c417a906d0daa170c0018001029a203c31d905d214a208c68f88211ab20964005860121620c8424a89e50a1542c64118d1f1042356430083210a1934f6836800300020534407863b20ba42944118d1f04b2002c009800f1b7610cc24a846110ae34f43e250af996e1fe2856c4030ff1427e0018001029a203c31d905d214a206451682590016134484f8c1d10cd427e82e800300020534407863b214a208c68f84d120da42b40c18507092a12b484f50ad800600040a6880f0c76429483688231a3e134485790ad0a0942be836800300020534407863b214a208c68f84d104b2002c7e3817d0a0e42b685684e50f4d42b60018001092a125c84f50ab8bce0182830c0c304dd279631882f509a21b542e1800300020534407863b04b2002c24b84ab09ea1e9c408903b0b261a844f287b4935726dc0ad899484b3096443380010006418442982f920ba26ac0a6880f20da42a64d68648a0f3204c832c2170f6941760018001029a203c146828120f1096682e881b14da096282ec00300020534407906110a60a044d58013001e41947a384490862205212cc2590002000c36c88112146199482e50a38006000424a84ab213f36f440a505d84b2000400186d910222d6c82e49ab84b2000c000814d101e18c431386370c7618e4433881310be1b6410885db10221f4c42b828d08ae26ac36a84e511022a5e6bd8b5a93570004001814d101e18e442f863b102618dc43386c306160c34131844706de018212cc003000205344078631152e427c4d586370c76219c40982590d9d26ae54b909f0c6242a443386cf04b2214c17a8273049e26ac85150a9952e09cc85188191352418485440d382ee02c4007800d0892034c078884ca153214c853c2f9049d428e54b82732149427e54b8273000600040a6880f213e219c31b90a3214b41b483250a3800600040a6880f213e219c31b85c3103228b43da821710a6428617c8daca13f170c54b8273000600040a6880f0bb6371c84ec6391951) (ReplayFast.packedGroup 6 0xe4009801112f215e417985930a762ccc72c862f1b8e20ac31e85d1145a43ac6d6406181a61064431803b0026004483a88610db615e432c853b16660a94317911106160c3410580611e86392c4f750758006000420c88630bea43442b78dc720ea1edc4088597223e1f4c891c5c50cca3712890c1f7034d37160ff82d51b89447e069814d001e00441508244a1a300ec009803d0022434283ac0d3054a15f48434a9994da1dca20cca9910be00440098b3310ae000c000856d0a1e14f420c87b70002000c2c9800b20ea447622b864d220b20846ac8ed89533000c00084190f6e41d431c8a990016430e32390699c56208254cc6390006000420c87b720ea0534009800f00222a6429e85930b5620443328647103629b4341899905a2091c4284a998006000483486390a82000c00084190f6e41d4069814d1092004c00780110c9a206c4108819104a29b44ea8a2d0de6430c4288245048e0a7c16887c5220a219c2e886690d5e1ab454c82fb07ba1ed4694911b102220b4342859f092a1bf421984b510b14416168800300021edc83a911d220a444288ec2d105ea3e32861c003000210643db90750c9a206c536854101a6425c43390c30006000488886d9220a444e16a8810a22318bc069814d0d9e1b447a185e302e244360d38270a20b000c00086d9220a2042867c0d321870c1442a5075829a09cc1489074a1231914429c82113aa214a715c9d51365214e2e28d10883300040018e2b0fa6214c6e38639051a1064001800108ae1fe2715c0d3029a003c008829d04891066001800110a6371c0a6800f0022192441089d508320b4412387d305aa204471585ab219d1066324882113aa000c00088531b8e10642c990cf1c551066324882113aa000c00088531b8e1064715c9b30015214e0098011218510660018001219e16ac715881081a7214c00180010832203c31d90910892444432488191352034c12751098a1a0f4c2025107a2362152069c14d01a60b44000800310a61ed417c88670cee2dc2069c0030002106440788532122112406988510f6a446c4088e5b1efb441c40d4e2b8cca20b220cd09108924444069885110a60534007800300020044122824705560ab432982d10f6e1f14715800b03fe106417a82f90f6a219c88d8677030a2044368832f214613447be87788833000c0008e2b0016034c428814d001e004412282ad0f8a0aac3db824705a24244224911120b6216442b8185003a100c19487750ef21c9c3c88d1f01c210641c54e2b800600040698851029a003c00882471c56219c886885305f2000c00080d310a205340078011048a0ab43e2824705a244448844e2ba1220534007801101a6214412286530006000488982f50f6a19dc5ef86d11c563d0a889c0030002034c428814d001e004412282ad0f8a091c16891110c122044884c18522120ca2886d1131021424642990910c76190431f886310be219c88688610db62aba886c0d310a20534007801110a6424431d8863048e0b440018001048a0aac3db82ad0f8a190442f81ff10d236ec42c9111221a215a88dc14d001e004488cc2e1048d42460698851029a003c001800100221ed412382d105c220448518cf101a62144000800310a642443da814d001e004412382e11b76216440890a305a2091417c88670cee0bd48888831106a20dc54a8d1f0de6191c43182ab055a1edc3e28869030a113c0ff850710c2445e26886db0da144563328ceaa1234444848511385c22152888c0d310a205341398e70a123034c428814d001e000c000801121221d7c6d48775104a191c4318245048e0ab41688f8d0f89443e25086670d09443600e84530ef2347c3ba87910e4e000c000818501c24424408910b0016100c79a841988321432885c6dd155d44263b9910794da44168518cf0a1ef103c250841ca17707fc854c4030c01278e18382c684b3044c16740d390aa441406986610cee278c43340d390a6000c0008259109a4414231880f0c76112406990e710b209d4324881b1472215c02d805d043e00ec01c8013002243dc0b5816d02261e9c24b840f08360d1442e90a905f2219c36886d521760bcc34a86d90a7a14fc2a785eca153000c0008259109a4414231880f0892214c31d8275215143de429827504b221340018001220a118c407863b0892192440c89a9197643da882c0d304b22134060800d001e03c401c9055088143de0a682cea0bb19ac7a3c4d51d7e2bda684c4610861034e12c884d000600040698b89a1ce20524f1c85305f2096413a89e2909712ac82c40d39096219c33488531096219c17c825904ea278c000800301a62044429884b10ce0be431f8039030e09644268275001e003407880b104a21d7c6d4883f104a1ac435784d109aa1e9c3388b891e8e203a5c4c86710a618fc13a843f0ba2171c42f88610dba43da4f1c63f109a212400180010892118c4078649103228b44d489b19c522a3c76040d390a6212c43382f90c7e00e40c382d52146198c3428c91106e1bcc069484ba0ba212a4d7c66716b5212e000800310961394276806100723a840a687b5060e0b3a425c259109a26bc42989b120ba212c4f182d11a122e2443184630dae321c36889f1087d2e2612c884d21ce2e2442c51039fbe007a873c4611b752e264298275089a42a24f1c853135e))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c82d87d30f8a319c42c4c998442219c31e80d3000600042a0861322520534855805f034e09c40618c98a157150411088670c7a034c00180010c2644a48558c9997220a8464c880ea157034c00180c31e870dc42234b918002000c3e987c50572416c42c80891721088611088550cf2034c00180010f6e1504894814d060a139488686d10daa170c7a190ab001609c406187c5227e433c1688d0aa27f44a4030885d000600043ba8777152a35643268c2910c6168436b8810a19f000c00087b7030a21a419481ff05ea21848868f430da9088642a800100061e9c069822105ea0c14433866b0c7a433c82d885921f220f452c50f9881e33aa867c001000619ac31e880f17ae20645168a588443000400187a70a82184c89480d3029a00e40078011221a0464867822110a20a8488d880f102218e4333905110590886030885d16960882867c00100721504886811900061e9c309912901a6433c3e982210eae2a94523881b0c9a218c153905b0f8a2164044840f1dc5433e000800300c2217488d90ce8443000c00086132252034c0a690f9054e416c3e288590112088416882d5059219cc40850f9a252053487c82cea21b034c0a6805b0196443287cc06110ba000c000880f0c7232945db90f910212ede0308bb6a27b032c13850cf8b362042856caa10a3d3dc62558e60909f0fdc0fe861e8c27215c0018001109e203c30988592252018442e864d1ec3421c40d4f558b3620b2738c06110ba0d1c42480891ea92b360308a0710b9213e4278f711099213e42788670002000c73887d301a6184c42c9129029a433c1358a5710221b5c337865b08721b42427c001000639c43e980d30c2621640a6913d10222b3432c8f710f8a42b413582f50ff20004001806110ba1ed4339818501120d147b08b31109e44b42bf8dc70016100c6b88ab50fda1254379869f05a2394a7b0c0890e4a1c9c51c87751e7e3d8472950ad830a0224030885d2252000c00080b101b61c945508a390f6a19cc42b83451e7e125475e8518a10f2a845034acd8006000489e88110dba002c73887d301a6184c42c9129029a3dc43e28089030a2b343e687d50e4e31ac37980db016209ac17a832d1ae207fc42f912d109d2b3600180011ee21f140c2913d10221b74005913f159a42b42854acd829a034c0008003227a20443098859092e1e9c3388635092a3dc43e281851ce21f4c04486dd2252134427a8a5d0916421c39480db01621ed4135844702260c045665087800600047b887c50016018442e8b1713aa45043278857210e0d1479a87b6a283000c000865d087e0d842a88ac71b8d44fe0018001215a143289ec001000639c43e9861310b244a47b88a570f89184e82d8612a2770bd413551398a0e44de3e6913595a606ca899c30517bd3df617d89b88c27000c000880f0c261f147be8001000639c43e9912901a60534899826a9efb000c00086130f8a39c43e991291efa44ce17a8dbd10220b54729912f9b061dd26ded12901a6000c00090cd1b7a1e9c24a8d2d09aa219c18287b49efb00040018e710c261f140c2912f1046347c7be8811219a36ec6de87a70872125442b85070a1a1354201886710c244c633786d90da13df600080031efa1f4a897d1290c993df616a8f7c8c271184309512ba19a204416a8bc49ee33dc4069512984e6000c0008e710fa644a414587c4a25344a4431912f22553dc62318f70a25f000400182731ce21f4c0698039001e0034144884f225e44c2895c273225544c601d800d0022075c0ed857f1e3942ae8559120a25f099c0778165030d39c60a68e70a25b034c0068011204315dc810512984e605340078011225144ae069814d1dd944a6146824510a1449e0a781510d6144961f6839aa23f099c2234f1d83e208324d1c6d50c161b4220cc6651331018600980110832218c03089a310c216ac4bc49a38006000420c88631e3a371c00980110bea171488f853f0b26449484389a2a24b0044009911f0a7e164c00180010832218c78e8dc70b8a034c15289a38f6e07fc4d185fca23f10644318f1d0afa215c00180010f6e371c2e2840303fe18044d1c001000610644318f1d13460bd46e385c501a61ff451687b5060a219c875c6690c7a1aba83ac1f5034d3c7600980111e39268e2fa80610832218c0698013000600040088dc70b8a41d429f853b0b2618bc87589a3054a421a4d1c0030002371c2e287b7034e07fc0fb85fd100231ac74689a310cd43ae0008003223e1f4c069814d04d209c413982a7054a02c43e287b703fe17f4400872721d636ec42c844f011228ea875c00300021124785801d0ff141d603080030002371c2e2841910c6447c3e980d3029a15f43db885703fe0a2483a81a721d541d60008003223e1f4c14481ff10ae1714069814d20ea43ae1348271054e02c43e2801d20b62164229808901ba1ca46ac90a8a0eb0004001911f0fa60a240ff80d303ee43ac83a82a70f8a00740da873d14163a3443391118cde1b3a875c5c50dae219c868c4031d1a1f8c30050758cb611240008003223e1f4c14480d31ea6416c3e28859003a02240c281b51c972cc4395874480c30004001841910c6447c3e9881100c2219c3348e4b001643442cb857d0ade1edc6e385cb1b89392e03088670002000c408841910c6447c3e9814d0076) (ReplayFast.packedGroup 6 0x413e1e48145008941361099052a0970b8c34e50238ce61a7c34d82e5137d407e207845116c1406634f86a30c6210cc29a82469ff3156c28f47f18aea067c2b241279dee141428383f9024e26e227dc897000a001c40944f78a22204a279c4fb0d0a13dc27987f089f720c441b8a950de6192427d83289eef2a3c89389949ebf29b467c4f4f8c8e3d364ee8ba89e6f027405281189e4f417c2474ead9116001c00287c49d3709d41274e95830612b42834e718282029a504c57d0afe00d401b85bc800300045044e318002412a6dec001209936ee000904e9a17000480c4a77800229da585c00116152a060008a8095f3000457c4c9980023d7a621c0011eed30160008f4c97ff000479b4b8980023d3a5a3c0011d35015e000805680ab000402a40178002005a43ec00110f9016600080588033000400c401b8002006a43cc00110f12a7e0008eac93fb00044fe45bb800216ea3d5c0010f5527fe0008b46937f000454f49bd800226f2433c00113fd217600089be808b000402243818c6212441c0849290af051409c82ca90a309dc6e9484d9712000442b88510032006c319884d0ace371c3dd8ad50892164c5b78bd6909b2b54428885d10ae18c442684650c9e2edc34f84330282219a5dbc3c706b12dae7fc8820909b2b5440788510f76215c224884d16d6206a428c8511713217c407485190a22b52586c5c517b5214642b85ab0016112442688231a3e2142558c3bd073527b619f851890cf08d4053485d8ff2000442b8da30d2618c434c8b470016125400080170036111c74a885f09a211244078cb71562213242bc001002e006c42e800b10ae125442f880f00c221344118d1f088e1344857485f8002217a42bc85d0c621a6c42b86d710cd215e407885d001618c43508ad50892213440d8aa505a2368c5508b0d08660cfc5d487bb10ae27b25b8c1e304192c3600080170036050411a8b23014d2b560008e9493db27b43e9486780021b8c42fc45f1d2921760008631002e006c42e869b0d422fc436e82d1100a203c31b806110be2c8c3e28299030a1fc619487f10ee9218609b811690bf0be483c485d90ba00046d189fd05c61ed242ec0010976015400b801b00b22f4c278844690af000431886a1209e08d41aa843290a3000400b801b088e2c8c26887c5180a1fe2426c64d04e6191400086330032005c00d863b0c6e18e440988051b8e09bc2b586cb088d018600080608c2704e408c422184f618ec718414d87a6408a069c243048e0aac0cb406188923a5201ec29d032d00ee00e8ad480272c3420f400d81122152001c0cb04d5000600680030002438c0008003001a20542248dba801b034c00180012252184c006884d054e0a7c40787d30c9a206c00988670c6e19a45c48aa100c2217401ccf271495004e000800301a6184c006884d053e1ed4009885f029a00ec01c8305007a218471a86d905e6342a01ec0010006018442e80d30c26003442682a7101e44a4007ce070c9900360068851220e003a008c6d90d9d003e007800d10a20004001861301a644a4150880f00c22ffc42e400f8002000c5db8810801b0004001801310be44a40068ad3152a32640018001225a1edc6bb8856801b00040018221102a003c16887b520b6000400180cf0442205462188110ce61dd4866821f01a6004c42f861300c2053401d8039007a0ae40d08185001a16f434e86e3060a2a2c138816902310036069801310be0684894814d001a00442ba81d903fa2dc4196400f80c221743ba80010006033c10f801310be184c8948dbd001639c440782b90c9a206c4118aa10e562ea4069801310be06843e687750002000c1108815225205340c28e5305ea09c405880df10ae0dfc007850c9ce3000c000912d1dd61eda6dec0010006088440a905b0eea033c10f80d30026217c3099129001a004415c81a10aea07640fe8ba29887018442e82d51886363e4188bc498872edc6214c998c9a203a621c0611afa21725c8c57515892b36526864c844344a4044822090ab0d14567422180c2423442e40138c2644a406980030002088415282a3053a203c3e287d317ae206c55290c510ae00040018acd0f4e184c069822105461f140c282a5101e2f5c4118d1f103629b431c829d0fa62e440078c430a1a134426a840310ce21848988854801f004c0078bce9723000c00080d30c260884152880f17ae2094379829d0fa60a8c3e282f51b7a444c7294acd80c22174001800101a6184c11082a5101e2f5c40d8a6d053a44ac3e9486381962166273844090ab26bc4084849a03e20c2110c22110ce2154069800300021edc30991291722175c42487d3159a218c153905b0f8a21640c2808914961c9459887f8959b018442e800300021edc42a822110ce2e442eb88490fa6184c894864317ae0ae440d882121ce2a843a188590a3e2b347388a4a909318f430980d31092000c00082a1053e446c40787c510222f5c0c286631036208c5368d1f2146310c28686810d0a136c1d682d713712e4611088670c7a215430980d30006000464c84d117220a8488d880f10222f5c3318d8e97230884433863d00c2217400180010c2644a40698b91054e439c407885917ae3d8442b4c998442219c31e80d300c2217400180010c2644a464c825f088e0d842a1885713aa208432688630542)) (q (ReplayFast.packedGroup 6 0x228c445842d085e025c19a8da2a2db20a445b863722c7115c322475b913e20a445b8977117e18dc268806f00da307441f8a950c8a397c228845d04e6228c44580f7199e1d6a8a4c6371ff925de33e897722c622bc8a4889ea2c700d401b850f0b8145264bb85930cca20a445b863908ae191440d8a6d1aba1a02615c035006e17024bbc829116e30ac4598977113e357422b91630d864524457850f0aea22ac44786650b360a5c6bd8680a29320a445b845700a2013c02986390c8a206c536889b1c021a1433391489c0318cc3178e00a2c720a445b807300e218842ed86cb115e199431c8645103629b434282d11bfe226a8afd1630859452627288a69f0f1e8c2024c2b913e30ac6aec051009e014c272849b114d30ae41488b709a22df441a8d1f196d30262508b7c96ab16845aa4b4da15a206a4bbc07300e2187c35f8624905320a444f47658b2e1d92414c03700a620a445585110736143c457854b0c5e01440278b4d1166357461588bf12ee1344643848b1176229c406849b229125de61588bf169a22cc20188291156143c45785c512ee11242a5862f181222ec36b869b0b2617ec4038d1f0a1606146494c098806112440688071a3e30242824c2b969a22cc41488ab0a1e22bc2e2803700a614441cd854b0c7a19a45b98d66973b20fc6358e8c969b20a4455850f0af22d342c98d5711761994288805306e225dc224845f08c6228c44584ab0d0220c441588350e4e28b468f8b9d117e1b6c32c8273030a295c283889309a21c4c223888f01623e1a5cec03700a620a445585110736143c457854b0c7a17445b986ac969b01cc038805100a6187c31286db0be520a64bb854b006e145c4148e8122d920a6451889f22be22cc50387d7145a27cc5a6882922aa22ea5a6cb4d115e457c45985170a9600d401b85930b82182445f863d0cd217443568591071a2dca5a6d15f1166145c4bb84490a96014c01b85130ae63a045cf8b9d073630ac8b688bf0b86228c334889f0a360d143eb8a2d16e61ab43148b4d148212ac45d516f8ca607725cec07300e200d401b8c8b1739458e7408432a2bf457c44985f50a2e25dc2a586330c5e00d401b845f113e228c2de8e811a3a165406989c918fe0b4441985c7178a22fc5d888baa2bf347444f8977192600dc2a589770a2e457c8b688a3068a1f8452987df148e11240448423095622ec8b191430451458e2fa85170a9618bc01a8037115e16f42ca91630d3545b68a88432a2bf145c74089778a9600dc4bb88a3085a0cd41ac854b12ee228c2168335085e014c28783711b4601d42214a9995320ca26edc4f1088125de4bb8ddb1156457c45986dd117645ae8aa889ea2d3112c8b3c59b16a545960c28d32a2bf376c455897722be227c1a28519139220cc63f85c7117e1b5c85a88baa2c7452c63f88bb0b961b5c45f516180a600dc268843f16e60ce41cd515f9bb616544554def976a1a825b9c62f16e5376e28788af0a2225dc039807100a2014c6ed88b30dba1b6c2bc88bb117e17cc30f86650c7a17442c984ab13760dc46f7882aa2bb04542484ddb9bb6457445d50d1835607626edc97721a2197436b88bf22be223c6ed889ea2bf09cc287854b0c5e01c40368051009e014c15282ab055e225c0d58f8b11160be40ec8aa90a562fda6edc4030a1e22bc31e85c503fe376a868c50f115e17142be889f111e457445d86d7117e07fc8684ddb9bb618028aec89f0a1e456c45749778a9618bc32b89770a1e15e42918525115e22cc34d889f085a22ec451915b901a12ac8a4c6eb0ffd25de2a5862f006a00dc4bb9149228e22ea63fc40318fd45268a488bf12ee22cc2e388ab0a9600dc2d08375115e144c1ac889f085a100c4518c7f8bf640c483c49779156452445f854b00e601c401b8aaf115e227c8a8842d11460d1463f88bb2296164c31085c312ee147a8accc6d0d5d25de31e897698ff452445f8aaf115e18f42a5862f0d3631fc2c991579b8214641b087d70cd237be5168deea293195c2a58037229222cc2bc88ab113e454421688a322aa182445d51558b36452e255844b16a70d145a885190c562d4a8a4c6570a9618bc2fa91491176452c2878d5d0a4a22bc366889f085a134440688a3100e12ac8a7cd1f1901452e8a591491176196c139914f11260aac156888f111607fc0c2888f115616843198035113e116400e8bd91002034c3939153810603828a7c8ab229222ec32d8273229d454619a8358a29f16846e9514ba29222ec2fa865b0cae18bc01a803322961b3c2e1854f1aba22ac2d082f3115e0aac150888f1776225a8a6c7e31b19452e45d865b0a9600d401982f505e60aac156823b111e222c21781ff11463fac25586eb0ee545262fa86570a9618bc01a80370d36148c2de4bb7866a2eda8a3c5bd0d3545162508a40a28700d4287854b115618bc168803705aa22ec34f86a10b2616f436e86d9116e22fc31b828d194945063348ceaa27f018c4dc512d880a142a5d5cbab114d44ae051842ea253084c1088908a23715fc1528658a2270b84650510d8b2a1642883ce8d1259439e136907504d5438e0a18b3f219f002405450af848a09040a090aea19b084c12090c585ba0b7c02250af83d60112855c21b1025428e2bb8a36a11b04340a350798b2a2de282fc4e70222123a82dc45f0859) (q (ReplayFast.packedGroup 6 0x1c401a8037179a22cc6d385c3227e22dc2bf8c1aa343126c58e8afd137544fe44b863f227d2c7626a8b1ca1430cdc1b84da7912e18fc6d388b7050235bc8504da7912e18fc17c8dad179a22cc44b863f05f220fc4218d1f234218fc17c8051009e014c26884d5114e369c8cf8f8a97732ee407751a18afe225c28b889f1a26228c225919f11261c4c51b86dd08c622ec44584ab1871467e3af8e9a979b225c5e6919ea143225c31f90a0a33f18fc45b913f8502434e323881913520a0469bc63f214d2f3628b8d1311462f3444582af08c6464451b8577113e22bc2e58d1b8b2a31fa5e6c5171a26228c44b863f05f2018c2278185179a134426c84db1a361f344ca8f291a6d346e44b827f089e1d7c3c8889f08060d141c183611a36111a5e6c27f030a113c5e6883f10861d7c68f8e950a1610041fd90d3227d2f3631f82f9064a2bdc35a86610b86172c44d88af0aee18d42b1821b1799344e2a5807100da014401a803720b6117c6ec83590662110c66e8d130cba066c2bb81ab03ad467640d919b954239fa8ccc1290651465e04182250146224a8cacd031115323e31b8c8ea3270b5c25a8684a32301bc036803301f203dc03a80aca31f0a0412a518d8ae2223a8c5c1a704dd462640d91878b362db25afc07300e2176c5af51858ade19628c1c2d1113619e4650518195a606da8bfc597117545f62cb8dc4a2f704548bbc679091d45d603182fb1329458600e829515e5450e19f85369b0f18f46c34e81907e20f437a8a6d08361a04589c33f162536ce56490f69b4f152c62ecdb3188f0c9424786350426369a622c3d307be17ea4c3c571130d30361118f8a971b00dc28b85bc845b08b431a4b73862a29fa414c695058d1d6e14090a68ea30a043a88c44864b30344518b731156227c1a28e81105222dc3ad88bb0a96018c226832511662e34326881b1032208c5508a2d1a3e2f0428c859317e222fc31b86691d2a1ac435686fd05f643625c6cb8d18ba22bc6238829116e0a0444b8c45053202ec4454325905222dc60688a3089a2dcc455889f1d0216545bc84030fbe27245508d1f10421ffc285864d064a2f62740cb8d18ba22bc6238c0d11461d6c45d8b730a9622ac41488b709a2458445f8d951166110405e80c9113e222c44b8299068a18ec7a74b8d96e631744578e81181a228c4558829116e01bc0368051009e014c8ba888b22ee45ec0778b8d0c76225c14f8f8b113e450c6344b8d889245d44458b731d0245dc4558c0d114620a445b8b8d0c9145ee62e88af017a311a8bbcc5d115e311c4149179116d45d66068829019e119a7b0cf610c8945c612280750f55430e0bd85069b63125c4534c5d981a228c41488b718ba2dcc4558829116e18e460688a3171a19126c8c33906e135e6805869a9ab734744594d2584e207141354c0d806e2dcc8a88c0c99532d343224c0d96e6152c8af40d78976035a5b9cb73009e0144029862f006e14441cd8d25092a303424588a7105222dc24b88a31806356a606c4d11a4a36c441f8829116e143c45786390eb622ec028804f00a62dcc60688b30b8a307445f84e5114e125c4518c031951356e28788af105222dc31c875b1176303486188b29a4b36c43ad88bb0a1e2dcc60688b30f9a20a445b8d2509a2356a692c50f0a22014c6bc8db10eb622ec2878b73181a22cc3e685111b46014c2248d911a493036039807100a2014c2d5861f0c4a1b642f94b739b6220fc2918c0d1166152c41488b70a1e22bc31c803700a614441cd875b11762fc445f8b7322ea424633486ac981b143c4578829116e18e460690909b632a5441488b70a1e22bc31c8645181b11242a591708eb7152c3ad4977822a0b323adc829116e1d6c4bb8db1181a113422d88a3111610fc04b917a981b25dc3ad8037181a228c2169151085a0cd4029850f1af30dc421f4c0d9b6225dc3ad8c0d0a22368c03a8440981b12ac6d88083105222dc4558c0d106245dc20e8a39103619143138d78a2ef20a445b8db1010612ac4558c0d106218ac6bc4c0d8dea2a54606841c9b6320a445b917d11160a6441488b70eb625dc21788a3089a11046d8881b0c922a4431c8897115e03246234db18eb625dc21f8339088245f4445842f114612ac41488b7089a18bc028804f00a629b46d1807b091e229c33391771b621a028bec75b00de25dc03680f1017a10fc8bdc3391b4545e6037806d04e603bc05d8281112d300663190f692ef013c02880530c5e1d6c01b89770a220e6c24588a70cca20a445b850f115e18e46d184490c66364444591790c92206c53683710936111c342807b05a230028bcc5111b46143c41488b700a60a1c44b80c91e8545de20784a10cca20a445b850f115e18e4319807300e21924630881b1042020c0448a6d13aa224c887868116fa0b442c988b3048e149c5c5861e9b2302f47a14c318b4222ca4bbc8ab089220a445b86331d02166c5fa851b0c7227244578821106619345e2827305a2450c618475b905222dc4bb88bf0c6e198c3ad84491b2222ac8b9c59b17e945b65168c069b2320a445b88bf0c6e13448ba8d908eb71d6c459889f105222dc4bb88bf0cc618dc268916d103620645508a2d0d5a170c8b9842d114645d450388aaa2eb143c41c517380e601c401b91510a4a14a430f5171913e20a445b845108ba) (ReplayFast.packedGroup 6 0x152c41c88bf0dae1a7c168869b0b26014c028804f1f1631446e84b6f9176166c0298051009e3e2c628889704ea374a504c769111622dc5cf863b112e32ac41c88bf14122dbc36c88b3177209cc151864d111e42144104bb98ed2222c45b8b9f0c76225c061806f00da2ee407b4ca785c21a823b5c76b05b52e7e41c88bf14122dbc45b875110362a8436c8d5a96df28245b785f50dc92dbe45988bb0b3622dc5b78b9f116e1da444586270c7618e444b88af195615d44478297185a1934449881b04220a7c5369146973f20e445f88b70a2e329c31c8b9f115d329e2cd88b716df2dbc3a84a09916e282445d8ca70ed2222c8e18d13111e471614b915ea3871124226854b2256228a8e0c0b11449344e2cd876911160aa465591c10502225c10891c3103629b46899146a3871da44458bd7115e0684061826ca38332ac8afd1890c99451e3b4888b0d061a0416884ab20a6228a653c8bb0b36014402780531f160a34616cd7d1062146c4cc89c90c4e3036410864694230b441104a09907222fc33785170a9622dc01a8a09006e451a504ca09115e20e445f8a11113e115c03880730bb618842c98575194e223a5dac2970c992826655889f17ae206c5508839117e19bc28b854b0d36164c28c8b79067e457c4514769985a35e44e488210ed222bc8e08839117e19bc2a591c31af21f845298051009e014c34d869f05a228246068839117e470c337854b1769470e6bc89c910421da44578839117e30b436b91c1a37e22da616cd790fc2294c41c88bf00a2013c02988bb185a3e2c1459042985b226c33b8325185946fe22d8bd69af335e45b488baa37b08041974d799a3a22cc41c88bf0db219bc2a58d78a3770a640439193237318ac6304bb5976a1a7a504c6d704e6196414a8a09111d1da63b4889e9a27189c5fa4baf867e2ea25afc211054221ca3bbc9c914411da628b8b5f11661da445b8777111e307c5d788bb0cca46e468988a2a3730d142558b54975f1da445b8b5f0a2e152c41c88bf006a00dc36b866f228d1dde0c2840308b2018c14a801d03fe46cc0da87450e861cac509877701c23cd41c488691fd604ac1a1902c8ed32d7c459859516be22cc201818508b20a6469888231a3e142c268850d104a1bcc40c89a91042356441c88bf237219bc33e80630bf631142e186d505ea0ca40978baf112e18ec12a8e9b05b602cc3b44baf96be22cc201818508b20a6469888231a3e142c2688839117e46e433788211ab217ec2e18baf0da946e65af88b30c86100c22c8839117e01440278053117616843728185053234c441088231ab2347c2fd850d0a16170c24d84d1114e19d43664b5f907222fc28b8b5f111e15d45cf4b5f907222fc5af88b700770a6401d8d30a36f1c0c38c809096bf1b6c5af51b597d222ea8d6cb851145469631b83fb0b9e40ea869c2271ae7020c2174cd39ae6191265fcaa10a39322e00480a6979b0a3c7a24b83999a1aba41ccbcd191646948d6883896e712ac4dd4839a34a2f3465f854b1916145c019888f1072376422f8b73014e0a842e888af1fe62e0a5b9c54b20b600dc00483589073228c6458839179a092c8d28f45052a322c66985c3064a227c00e834516e63cd41c3840306c222cc2b9856296e72f3412591a51e8a061466986a500a2013c3c7879714da1cb407080df011202c48698b73112546ce00e8295030a07fc201850b236346043e651ad983e20e28d5c4651fe5334e1258cd31e8946a61d983ad0a19469645b8637179a1d448d2881aa3470c840d74f7989b23de2645cbcd04961a94028804f191618dc31e88b7115e152c7a28c1f030a223c44f829508b231448d183152352224c15091ab235a228a8d7c55b140d46b61928051009e014c31a90d31c8e19e415f88311176229c61986f521ed46ae150832508be391c5558ff30dc146a622c801d18ce228c6ec845f1e12020c8d3c72501c1468e5e6824b1e8a227c22c8c1f111e007414a8185234602c406f8725234b29b4869889aa3470074028804f00a629fc7c58c670366228c39f845f1e11322e44d8c8b179a085c1928634a3070a2c52b4c8b80a2013c02986610ce619e445d88a71916135466a513f89aa1ab2637cc6f0d69434e1928e470dda322c45d43ff84220ffa723c6730dd9369e24b85068ea3191c32284490ea1322e028804f00a619e44538c2b89362f0a60dc2970c8d2f3644b863f179a223c13e8c2b188e22bc60d90d3116d311e13e863f0a8a1fb46d490a6983730ac60d8bcd111e225c31f82f9191622cc62386610b2a369a645c07300e215cc36e86250b26391a623cc2b179a223c0ff8c470eee35646878600988f2f3444781ff1856306c2a5889704fa0be419382d10d42164c70985fc8ed31da44ca4c2b9836225c5e6888f04fa18fc2e18c2b107e2a5432388b70ba2311c4574c2b8ba222bc60d85c31856311e6458b82985722dc44b8bcd111e09f431f8c1b17f2152c028804f00a630ac7c58ca50442164c5fb4c2b97f219a4027805100a62c744538af709a2311a60dc8bb0b3630ac45d8663179a223c44b863f05f20144352804f062e014c8d08c1b114e224c72788b3227e1abc41e8a6d23061a0a89fc6a500e601c42e185d10c3e188445785730dbd393e2e38da79c9e30a2615c5171855306e13e82d5149e39625e6c51700e6)))) (q (q (ReplayFast.packedGroup 6 0x228c255832517651d4654888390f5a228c25583250ea22ece64986808ea31da44558831152a2ecc45b8297111e06445e88750976727ac447829504fa3d12548c051009e014c7c58a91176609d4628c28b1e892ece0298051009e3e2c14688b69523014c028804f1f161eb445184ab152220c43444a918ea6014c028804f20863e2a41cc7ad114612ac028804f00a620e445b844d17663e2c44d8217112e09ec67a8a909327022413c822490732ecc0298051009e3e2c3d688a309561a2441887531072014c028804f1f16223c628889704ee410a41cc7ad114612ac028804f00a627ac7c586650d0220c43a989931072222a4c9cb8504f2314a41cc9eb055e118c8c847ad8cca1eb445b854b1bb21eb445b88391a1e27ac1928033014e264c03c86351e5b19dc44d4d0f8ed222ac62ec57d1a1d264e4c988af117e18f441c87ad116e222c62e805300a2013c4f58f8b0ed222ac2be82a5112e32ac16a8e9d85f2034457b4c5d90721eb445b876911562e5622f8e1893d71da4455857d00e201b45ca47ad932622bc4f5863900a6014402787ad1f16222c22d8b75103629b420c4a1d89b22b7a4f5ca1d1b46025c8bc805300a2013c3d68f8b05aa264c457863913d620c42a58f2c93d7014c028804f0f5a3e2c4f58fd08f5b287441c8769115606443d68c5d1ba3028c6bcc2a90489317650e8993115e18e4445845b0c8a206c536832500a2013c0298c5d0d02126c453889b0cf232526adcaf7117d317619286611929287641c8769115619f41928035006600dc00483530a9610b42198461014e064429d853d0af616fa4f5c4950d11264e41c87691156264c50e800906a6354462e88b7006627ac74e4ccf85aa293a50ec8391326368c3b488ab0ae20c942a58ccf143a22da667cd131baa376435d80790c69287641c8993143a068444b889f08ae333c548881b14da1a94192866513321a04449849b0eb2325250ecda3113e1da445585710cfa0c94038806d006a00dc0ee85650ace09cc2ed8361116616fc20185370a960cfc6ad88b708ae28743264d5b9a261afc6ea499391361da445588bf1326014c028804f1072356c7c58d79113e15c410b88970c7e3cec4188dd1152a32ac45b845704f6192279dc05300a2013c72c8f8a9d3b10b42198dd388c2029a6e8c63f0cc61da44558571064a20ac51686ad0b860db42b14d79913635ce10d8da29ab71da445587ad06a635424c9c99311352e560c88b9498bb1da4455854b18ba10cc1a98da298bb1da4455803318ba11942148d51014d31763b488ab0ae200cc5318a37055e029a4c9c8bf113e20e43b488ab0ae20c94028804f00a6152c31a8679114e3a7424d8993116e307c62e49938cc6115c31b89929a27376403a8a009a1f1194157865c99bb19dc31a4cab8a96134462ecdd908be197466e8a0096df0be474d4839907222dc5b788af0c72223c6558897050a191c40c89a91042275440d8a6d0cca3174340824f05ea3a342a288bf0b86357436a4cab8c720c943328c510c6a1d4462ec051009e014c40d8a6d0d02126c618c89b0cf2229a5b7c8390ed222ac33e8325006a00dc5b78c31143208441a981951de614f42b685be986322dc19286351136014402780530cee19e445f88a70c6e126c4dd8831152a1d425b7c839116e223c44b863b050a191c40d8a6d19e620e445b88970c76223c1428b6f117e30c42e185db1166343c81d4c3180a20c943b488ab034a20e445b888f112e0a1431d8647103226a42b2856d116630c41298159049d30c64478839116e225c142863b0c8e20846ac806309623cec25789b70b9226525b7c839116e223c44b82850c76191c40c8a2d103629b40318663137638a425784b116de22cc8d289b896df013c02880530936229c25884af092a22dc4478897050a18ec3238819145a198c714806316de2ff62ea89b896df1da4455856d0cc6014c01b86ad09a2226c41d867917f920e622f88389413020c39580e090731da4455888f1412298c4578839116615e432e4839913e20e444584590a96100c5b78c309413223c41c888b0ed222ac44f8273141215e42b788b3115e2e7c618c80110192e7e00e9134941309cc44f888f1072222c00e8a091166100c0ff89a5230220025b7c7911f46416a504c86b117e198c139888f113e222c00e854b00a2013c02981851412224c150889716961c8c5168b1d15ee229c2688c5c9697227c22c854b1ee60382504c88b030a09cc44f8459111e00742a58e5910621c9c6b980e09073152c3b488ab00a2013c0298d0308ca3e2c50488b30af221ac45f8e5905aa0a2441c88309413014c028804f1a063e2c232889f0a96100c16a8289134a200441cc753232e10ba3b4c7691062156c6bc476980a601440278769111628246188d031f1620e445f8b4b0dae22ec5cf8b6f064a2664649c6610c6930c65048839117e2d2c36b88bb22d6228a5dcc9c910662f0a5c6c5c5115d2d2e0298051009e2ee47c58b8d11762e7c504854b0ed2222c6188c930cb610bc13982d51696465a649cb8d1176014c028804f17723e2c5cf88a3095635fc3444c3194121da46494bb994121da45c3888a971b282441c88bf0c1200d441c88bf0cde152c5c6869a973f152c41c88bf0b262e7c2cd91b4973f282441c88bf0dae1b6c61888ba96df2ecc3188b6f1412) (q (ReplayFast.packedGroup 6 0x22fc2a58bf0845b2fe40198b9f045a152c6f7422d8ed222ac0198d57116e18dc8b1881913522fe41928051009e014c7c5889b0dda2dbc44b40d797ee088a019c03311662fe445d8bb30ea100d634786e080671da4455806d07020d4c1168325006a00cc7d180d71ae61a821c0c68b117e22cc201806d1146112c1c0833f1ab6014402780530ce22c64453438180da00dc1ab83330012228c225868b117e08b44598403067e0c94028804f00a62c644538d0f1176286431a804f006630541c04b1989aa103c24b8ee90a091a2e11688b31a1e22ec337868b1433152c350468b916608b468788bb143222dc345859908ae19bc2018b19115e0b4468788bb00c62f4441088251ab21bcc5d5888f03fe40dc14b832f0b922e860be8ba097571da445583250ae230cc29c4b1988ae18e42e289a717a12866337854b17611a2e459840308ae1a2c45785c50bf6200454a8bd08d1722cc68788bb0cde08b42a586a108ae100c3b488ab064a2f444108c331ab214e44d2918c845b22cc201806d067e1da445583250a5e08b445b84570d162f44601882116322c5c2e18c548d1722dc3b488ab00da14bc2c9806d006e0d5c198840318a620846ac85fb0b86171473488ae845b00d401b85bf0b2622cc201806d0ed222ac02880530a9608b436b85ef175600d401b85bf045a1b5c45f868b0ed222ac03683530cd214bc1928051009e014c31a8c9514323e2c44b8cab04ea31e2116c54b006a00dc2df8769115601b429788b3064a00cc842866f0cae196434f8449045a0d4c6b9c635192a35cc175422d80da014c6e1833f064a014402780350066228c11682eb0c6a0b0415d84910da2229c2688497081e3ba464050858a9600d401b85bf0b2622cc201806d0ed222ac02880530bde42145d5c35706622eaa842c769115601b42978dd497573b6c5d588ae97ab1da4455807300e22f527d1cd5b116538f689381269b47135424d850498ab0e0c1b085c50ac622ba58cc4570b262e7c45984030bf608be513864c80df1bf426d8d2880db08bc3b488ab064a14dc2c98b9f1166315445b8b19115e01b46a88c53220a223a036cb19115e0c943b488ab045e14dc5cf88b318aa22dc2018035006e16fc2c9853b0a9601bc0368051009e014c7c58c53103620845528d590bf6170c2e385630aca22fc1b6866f1b463bcc31a8ac5037601f403c889701de10cc13d91ad11152c661928769115608bc29b8b9f1166315445b84570806164c31c85c5163217ea62ac3250ed222ac1178537173e22cc2018035006e16fc2c9853b0a9601440298e3d115e17b47d18bab0cde1b5c34f8659047231527d1c54b064a00d401989eb175619bc36b86350d3e42643674bab91661714028804f00a622fc31e86690bf61ffc3fe870b145a164460e838d09a213545d54e3d8a96416c4518035006e0c943b488ab045e14dc5cf85bf116614ec028804f00a63e8c7c59085183e38f444b836d1b4642e445f85ef0aca06ec32e863f00a2013c029803708c610dc445808904f2089c3a78a2d183a135444d8d15114d42e61928035006619bc36b86350d3e086c1755085864a1da477988aa9f470c943b488ab045e14dc5cf88b30b26354444781ff17b2200456981b711163cee23182ad0cb906de00e8295036d38f63b488ab064a014402985671db606ec2f786d71bb937b62ed861e9aef20843224b19963220026adc8bb1a1f165c3a84b8d842e0c14134422f8ed222ac5c688b30af215ec2b688b7111e08bc139829105360a14449888b112e33d610880c321cd08be5c688b30ed222ac2bc88b70ada22bc2bd888f00a233d444981a71a1e35d444b863908ae08bc0588dec845f1da44558325173e14f4037806d1ab618d411b822f01dd356e31c84570c96208440c89d5145a19845cf807300e215142a485c306c2188422384d10d76356a6bac21101860a7c1364d0f916e115c4458a21803a06cc3a18a2099eb2e344598b9f0ed222ac2bd821f0ed222ac19280351863065429e4bcd93a210ca5cfc7691156164c2d58c30971b1da44558b8d116e15f42b78b9f10022f3253ec01d14fa2e125e6c8af111e100c0ff8cb4973f2e3445b8769115615f44478b9f04fa223c14a8f44973f2e3445b8769115615f42b7854b20b62e7c3af8ad3111e2f346bb8f44992708448b890e6979b1da4455857d111e35d43b488ab0ade22bc320806f00da0ab42318d6d01ed2e7e3af8727114622bc447806f00da0144027803300a63e2c5e68c930c822e7c129888b0162118c07880ad088600241b84c93911e014c028804f1f16112c7a28089030a2cc25e6c27717992e365c68a9518a7115c5e84c318ea222ea5e8c64d0ed222ac14682971126223c322819117a12e365c68bb30b26152c3b488ab064a30c4350853d18670b441928051009e00d401980530c6a08cc7c582eb0442391c44b4c31a2fe2e325d9cbf922fd2a1e31b84d9150d2e3640084030bf6180c3b488ab03fe223c2b88b8c907312ac4dd863721711eb62018d591c791d463d688a30ea22ecc4188a95107222dc548c44d0c9920e65d988310e4e1d4454888390f5a228c33e8c31112e0a844f5888f064a00d40198f450c6a227c2278185003a038406f8c3301620bc415f8a7e986320e45d9882b145a0c94028804f00a618d479688bf163a30c25d9c8390f5a) (ReplayFast.packedGroup 6 0xec4380522980662eac0028007003615a2913c033097a12e402252258146488e09f842ea4430a344c4521f8cde19c44ab521d83ce066a90dc137023148661518eeca42f14444075215806636ec34e921383d2091a908c033000e203a906c033241a13bc2768004a41f1344368520d80663abc407520b8d9e2ec413852098066064481c853b078e42ba903c4510c89481617c896ea40719045058548a403190465e89d704a1431601990c4a3ff079c8fec14505e147ee0f581e9049147e62558bc2a3ef00cc02289bd072e122a8fac033000e1eda5fcc03304da159c5fc8564a3e7085c49251f18cee24928f7cad70bf547b61f691eb8926289424591e9827237b28f3c913105e245a8f2c44123c701d406651e18cee278a719c1731c652b0e561851e9e070d34781850aa3bf09dc320851f0fae1f844d4874714a6093c0d7831b0445477631985671cd2476e0fb81a4a3b3010c0cd51d78432283c150807510e531be31e8c6ea3ab12e424851d385f21ad28e8d1cf12ea199c4ab51cf8cc619ac4aa51cd92da198c4b7471b8066001400387b48e2b1c5438d51cb8286090a8e4c0c904e1471e10d87d2a387179c36a4ded82d237b23b1c48f07761d8a8dac4db132946460b99190a35b165c48051a58ada15928cbc4a11375465633486b0a32305ac52e518d821a0b328c0c66d19d545fe22b88f6a2f3045402c51758cca43e20abc47b08ea055c07f516b8bc21b328a3c2050c41444e0638054a20b044402a50f18cc626ec31f8cd4a1d7198c4dd8afd15ed42e62c98b50a143189c5aa5099906242162ad8520a0fb0d146e0503583461592813c66519aa2f0a80bcbc3202320c47d1c55b16d13e7683c88f69f1f24042e389069ec3315c41e4f5b8ba2311a7a2c3450ec93cb683386809e3709d414488dc9dd305bc1874edf8926122c09c81169daf00fc2674def924e16844914ded80f6045a6f3c9351a730d142258d389b3702244634d73806600146854d5d92862c6447f4d5b9202171447f4d57a2b624ca687c3bb0735340e856878e99ef0bbc249848b02720f142674cab99da32f264ac44f030a31245bd4c558b8a16546194c53833a09a2628c089051628ea619cc7f1275307e0fc85ec982b19b463e4c118066001c0028810980707c40ee4bffa1fe2d6a5fcc16f13e12f56183890897a31a245dbc8311767156c6f84bb183ee2eae0198bfe973f00cc2778eaf000a13ec00c801704e12d667108680969703ec1674b19a306234252bc5a110a128661478c6693d7165481a48b78c7a22da459c2971165228e2b78f5a910b116c45145eb843222122f4c033026a0112265c5e900be17aa263c4c70082132a4d7c4531f3922fe144907c8ecb19943b248bb889e3e3a45bc6691dbd22ce22d8d2c915f11447b048ab85223292451c2991a59227e2d690109137112c78d48978ba243aa3f8c5df0fe10536035814c912719ac80b488f8cee379a445c67322251f762888ed68ed30fa485047518a522eda2a5c07b204d0e061828924864b00cc00280071b8d08b60198005000e21e2038c0330fb901b622684ab0c9a206c51c8a6d19ee106a029c72d0f65014617a86ae806700cc44f404f85a2020c12140378ce218d2019c76911560c94028804f00a600cc5cf822d11760e0445b857917aa1b6c45f8037112e01b444989eb0542223c32e844900e2061414a801d226a1f3444d86ed08be19e44538e2100e713542834071870222dc01b8f4480db0e0445b803718a208b445d82d5006e225c1c088b700662e7c5ea86db117e152c038806d1e8a18f422c81850446295c45787571146307c3958dd9111e020c5984071845a22ec16a90f0806f0e0445b8033173e2f5436d88bf045a22ec028804f00a618fc036883f0ea600dc5838f8a806f222c451844b0ea20e0445b89eb111e09f40198b9f17aa1b6c45f863f00da20fc635883d00e201cc3b488ab0af2187c2e1803716b1222e1c088b713d6223c13e8033173e2f5436d88bf0c7e01b441f87271a06222c0c2801d16951d461c088b713d6223c13e8033173e2f5436d88bf0c7e01b442286f305f208b445d87510cfe12ac19488a3030a4652345c275044501b611688bb070222dc0198b9f17aa1b6c45f866300e201cc3b488ab0af2187c2e1832500a2013c02986ad0d5e226c26a82f9114e225c031c6790dd900de11688bb0ea21da445580330b3e0e0445b8b9f17aa1b6c45f8a6d20b2224c331807100e615e430f85c300c61a1416882d7113626dc109806d1116061401b87230e4e28b43e686af1ef245d2036c381116e00cc5cf8bd50db622fc11688bb14da4164449889b0426198c34282d1147201b419f8d03055a228c1218083084500de031822d11761d443b488ab0066167c3818719070222dc44989eb111e0c942bc806d00a200dc00e80e10106090c04882a1082606947168356870300cc5cf8769115601cc03883810d1618e4457856d1bd91a2e11688bb08ae2f4440d8a6d07023cb440c89a900da00cc5cf876911560c94039807100a2013c02986350d16187c2bd856d111e2b8414b88b3112e093c12982f501621b5444d8a251aba084c45389af1f1522ce1c083251e5a366a345c38108ae2f4441089d50066170c2ed8b58870308b445d86430ea200cc5cf807300e2014402986df182108b60198b9f045a))) (q (ReplayFast.packedGroup 6 0x236422d88f105360f34268863912d2190c2a992a10c9a20844118b171a3e25bc47888bd11b224f42c48467003a100c77d851708263c0a950c56d08ce21d4439880508523a5a8dbc63722422ebc94784d10c7225a40de88d90422087c2b58513100a032494b844304da23c4139893d003a24f446c8d311046347c3958449117a190c2338185110a104c07083ab025a46da947c17307e607e47b1c005000e20125d7c637037a448446c92a10c7225a45d78299127a11741b6836105ea190c40280c9252e1104478801d0c9a20844118825162e1cac68f86f3070e0e2419f83a9251e119a0bfc17f1ec54a3e00e88bd013a10cc0c283f9092a037c07085070652056c09589b8975f4a8431b8639224225a40de88d9255a0a644028513088e10fc0b78267255611242b5856712de07e49478d730c9a25841f6881b067a2a845d7528f8ae223c4947893ca55b032422352ab8192099c95492770ad54aa62ee85df1ae54a8631b9121037a236431c8969253e23c410892a104e202c449e801d08ba0a6c785c64d10461cac78552a191b24aa494f88f103463014950843ea5534a7c47880cb08824a86950893ca54f188c30d81e504154a862248a20a2430844890830d019609ac14e827304e213bc02d81bd25424a9c36a92a5034d4a9e06584ef0882112433b88c7124e237c0ff864d123a208400e874303694a9627780cb0ac2111a950d121061a0844065826b053a18e495088e90bb6274c46f52a38b76187a950c1bd0c8639ac9509121061a13bc10880cb04d60a74138805b216e176c0d352a1837a231c510891ca53f084414e8c96a4370db41b780050035448689083050c72486c492529784220a7492e521ba2420c2c90d92970d821b0c94e836f088d4a76914822d0aa2111a94bd21b22420c2c17a81bd04224a5c1368a4904e64a7494d89f10bca176c937800523ea3ab4897800aa53b4484185830509da1c6a94dc6cd0c5e111c1b7822ca52f01c42769272a243084490d8271037a18e489084d125362344272894f23e2061422d8639124a4a5c163529b83464a662768baaa527126c44251218422486c135829d04e24484939c1a3180a111a890c6390c8644848f886d10daa1b942f08bb0a24319bc89086d4a437190c949921b24e54a5e31382d105c2259c94ac49b1991486e33b80c904224a5427282cf2436343294ac6770da242dc948888b0dc949ce31c9273124937a633a8de8a25f116c8978feaa52718e49398380a523178c2f08d0aa51f0a646988821251b1d0c61f528ba16e2492944c1dd03b60784106528786d20162942c211053a314a939c0c9161e49cc941d2770ad60db400b528192662f1449d52778a26005a939cb0f019202c40de821104c2099c0d181a11a16301400b902909da19bc33a86d3087e11249398873010649da93fc7ab015249ee01f8196a4ef49dc93d829b153a1934499893b1262206c2cd927d94da37ea93dc8cf11ae23342cd829724f335ec6fd4a9d853600743268a9d01b949de46088e711de23942cd8dfb053228ec93ac72d106d49ce73486430ada1b92510c29b144149c66e18432837b030c0de526d83460c2c1344b0f8bca179c6b941bda4da06f4587829f042209b413581a3061a0064038836b24dd3b8e51c8ee2a4df3abc223526d8c722c3c14f82111dda0c34185832509da030c6ba81bd088e0da400c41bd961e0a7c10880bb012a09b4135830d24da439c040926f037a0912936cb0f0176084414f826d04d60c2c186926d00e149be0778133030d49b6602926b89da111a587cb0f20af18dc4964b0f853e084431c86370c5249ac4b48eed1aea030c0d181a1060601c45c48c0524d2255c591894b20ae20142898443088e112474b833f092e2c3c20d50579aea0a7c1088eed0606068c60281a10186025422380810052042482b526b853e08441828eeca4d30a5c47850b7860a42da933cabd0a11499610a8804a4c7215c0225261911e1b3c2f08d72a4bf0b846538243013e26fa92ec1a104d9496e31b864508a224ca92cc4a108f5495e30b861103d93e5e6ec905b02820f1c0224f7785aa198c3ba8831107e0ca472c8b5b1eee04a47cb52558c7218ec48950af853a0844857525385320a0446252518cda2482926c9ff24864932927c2d115162492926c69d0d36130c6dd524b8ce618d2924c30b0346470c3188268a48f2e5c7e34d678ba2359a7f5c1ff1fd5491634f869b248716c46dd52418b262f6a91fc5e70d9d48f6166816b023148ee172923985c6011291bc69f0d360b9453b5235871e26e274cca771d3148ce91789ff24630b8c4fe522f8db2408a651c2411946091a827c27d1a6d288e13982451d6d220e2348883144500ce019904ea15f00cc85750cd80664332811c0332045000601980009c6300cc7184dbd806636f26ddc0331b75342e0198d0a94ef00cc53b4b0b80662c2a540c03315012be60198af8993300cc64c4b3580662cd2602c03318092e260198b88968f00cc5a3400580660012003c033000d3abe0198eae93fb00cc4fe45bb806616ea501c033140536fe0198dbe908f00cc42349ff806627fa4dfc033137d26f601989bc93f700cc4fd48678066219a012c0330049009e019802693e300cc4f8404580660112916c2cd058e184e0b58612935b18e44d68646a457088c113851f0256) (q (ReplayFast.packedGroup 6 0x13b42778325061619bc8f9811d11d200444b181ff09ca253c26882910c52189c09091f10ee61ffc197886f0a061d3c81b89a50efa4a862c68474a3e70b4464e8924a3e313944a784d10c52189c552879f08ee03ec927886e82430a4431486270c9a206c411879f1a3e11dc28385050242052c7e340118cde178c0084ea1801218e48db88d10186282427281bd11fe0474474829108c23acc04180a1126a3a8422b924f17dd46de268811d037a190c06782b9110a282431c84ed09de0c9418585eb1b8e13944a78495092e250c8f9826b24da10e419a842c823b282431c91b7023a47c427784ed064a4ae46e351f1823a46dc8f8805d01963d0a8f8c639236e04748f88371255a371a8f8c639236e282402f811d124a42dc1f892a11b8d1b2e1c08a08823b18e48db8a09070218e48db8a0923e206f431c91b711fe282436589432582234414992c708b6061408e86d52262170c4b18935080634c440d882110462a946ac8d1f0bf614342c984950d420b44968411d8c721b2c8db8943001206f447f8a0909de1394969924f1f3e047408c8e47098a0cd421952d38c72234422d829317da4b461498222a59f1d348de52c7a36e18e450486cb12864b0446892c7001206f447f86430c4e259c16a92cf09a213944a7845b030a4a52967c4470daa1b4406592910dc94b360c282d5133646f2965c19d04e14b1e31c91b714120ce496391f10c694b26185830d000d4b1e31c91b723e54b162188a85014d4b060618f0705464afe757928f833a09ba8dbc6cb236e282264fc64d0a32112464f526d8cde18d28dbc1a1236e06843198219133a15ac2f382190c6606842b585e50eee2894937844708861e9c02a881509a21184756884d25263042436cc3f20ae0c2c36392c08d97190c5048413037a4afc31c88ff10da49b413986caa4db068461f925d192e49b43bb928f2583486c2b5486d837a4afc31d8a090c7223fc10c87d306da21b295fc28d0d964afc863c639018623440588455218d4afe31c86cb14124afc00492b925824b0e95684ef25414b061b884ed07e24a2a95fc6cb0826282432192bf061a13bc22092c12432119a960c63923e54afe36586390826282432186291b8e4aec185819d04de0a8c4688467088213442728c95092e253a95dc00706d249ba95cc219061606748e452b7892e3252947c30d0616486c9508633251d1b2e504863b0d960864436899d86da006a436c2190c6606844c3899d0ad615d42e185e70eee49bc43687bb2567346c005477781962c3a365c1a1082628243218c3f20ae0c2c90d898725424a3c2b3856b0aea179458786cb000e11143fc87bb001611243bb9078a5434ab42768004a51f144c0d0927715aa09b41518466a36f30fc82b830b24360c1438d85e509da15ac95685130f69415e61f827123922c3c9414f0388aa11444644c3f861a44f2504c1bd0c6e241c31c8969051a282461f80c30196032446c92771e06068c0d08c05175623c4402843f09c63a5c2688957110a125c49e894b003a415a781c637127a30fc31b863912d2032406188d908ba3c0c31b863912d206f44838a09187e4a3c146864d10362a8438592a10c6e18e44b48c3f0196032493b856b255225bc2e180c3037a190c31382690572261c4b08ba9221a46dc402528f819249dc78192b3087d313e16a8328987f18dc50484410c7225a4221836d1ea230fc138817306de20140028301125930fe31b863912d22824221893d06da3d4422081bd120e0a340d18c05100a05b404084570c9a020c5264a09837a18dc31c89690c8630fc1b6843b086e3d4495c92b703463014402928f04d60ae45048c4ea56f0db47a8843708764ada95cc6370c7225a461f836d1ea210dc21d81a1256f09c4947c92d1e170dbc501830106064a7261fc449037a18dc483828d0c7225a461f80b10186032446c92771e1623c40d089870ace15ac49e89610aea170c326896f104216546ac8bda9e1711241468637127a007478550c798a2431c3924c3f8c6e24f431b863912d2112461f8961256e23c4223928f0aea25bc0de8907051a003a947c1a10ad226749478270987f18dc22384d1089206f4483828d117a18e44b4850f130e23c461f8b23127a252c326881b1042208c552879f1ab2347c79c889b0dfa4ae44b7856d162a158c95d92bd9762159a95dc8bd0dfa1cbc26886290c4e05242738957092e03fc23b52b9880640dc28585c902fa34a261fc6370c7225a44c38447089206f4483828d0c864ae44b7864d10421d0c61f893c930f143c4c34c3f91b230fc47852b98a1e15b42b3856303424a3c15c85eb100a3bcc1a98466a56f06f431b890705221934510881b11b22a840618b23140e252a890d12112954ad6784881aa5674a3c2b552b186da15aa957c33d1d2e0e72955c0c924ed4a8610b892ca243125c78f5057867e0d4c56189609e070db44024baf83e21882504c10f125906f631c8637037a448446c8969175e3c0c504817324360c0482b4a09887a4a5c478829b127a007422e836d086e2b541088271034630140c2816d1a62020450488229e07448431b863912d23c0c94f88f1037a236401d893ca36f0cfc1c6833c9e0718dc0de9121175e05cc8db807104ce18e44b481a31712255c0d0825d251e084432184431e0639a42b188050a1e21d42334f038c6e) (ReplayFast.packedGroup 6 0x478622b8d7a8c7318ec08e92550c6e246c2ed863923c148ae4ce8562a3c3281408e9255033e18ec31b891b1b2a246461686c71222486c21f844922bd327e2779298940b18ec08e86371236478431792550bb6281448c86d90d9e462c6ca84ed09de2f540024a05823a18ec50288f3185a1b1c48886271d4e0b544cc90dd1062020c2ad8a9512162de464f890ca3c318ec08e8a0511e630b492a86371236176c2b5890b06da115c326881b154a088c48490ab05aa49b448c4a05823a495450286370c76246c2ed90572317144c4094c278c52309a819c56b24ee28925e5c66f23152816616863b023a495431b891b0bb628142b5862f12162f2c26884e5121e115c326881b0f3e40cc24b849b121a24648c5c6d9249940ce10a811d0c7618a4313888508ee231407d8095200702f40404a05842a0474616863b0c6e246c314862712162f2c26884e5087a10dc48784570c9a206c3cf8a05110a11dc46280fb012a0202502c495092e28144864bcb823a18ec3638911185a495431b891b1b2a246480188c51a62206c5508a6d179624347538b789797047431d8911013a3a9c5e58bc2a007047431d8629017a110422484610c9a243440d8345095628e420d4c2d8c6e18ec08e891b24aa176c139828d052e494c47988dd0aea30b42b285690c5e18cc4ce8095017a02041228243031a04dc8018d950daa0af4178500389de10dc0c380f2985b047431d829711ba0a3447992530c6e246c92a819f185a18cc289855f1026025405e8081088e05b494c4c2d823a18ec14b88dd24aa067c2ba86371236176c2b1863924351b1e31d811d24aa18dc48d85db0a1e15b42b1836d0d8e09cc146829711e62374904821510251b1e08e92550a1e15b458a86370c76246c2ed85651216225431386c709a213bc272822d00e2243c22b80110c9a246440d8823093629b468f8a098a0e1a140be81268d8f047492a850f0ada2c5431b863b1236176c2b286c700e221b636a867712111b1e31d811d24aa18dc48d85db0c73274c48444fd8b3630b20a3c695028d06f668e8595206504860b68cee823b048408e8a09037a18ec27e862f0c6218e436286c906160c34363929b04ce21b2364c6d30eee09c495292728d8b18bc27784ed0d921b147d0822c8c73282431d81bd023a048427e86310c861af435d90030c72068c924827101860ae2863c8ef1cef235c73b896ca007282431d81bd023a048427e86770cde24ac0de8a09023a048431d84fd0d7a1aec0658441089218c413582731af606f4504811d024218ec27e867711ea18dc31387591c17126c5ad46398c7606f4504811d024213f435c86bb0cee18bc90d8447087e158c06188f5023a18e414890028c73282431d81bd023a048427e867711be282431d81bd023a048427e84490c9a206c55288210e8629b45508a090cee19bc09086370c7215b448e90c70eb2382c49350c79442235a31ccf4b124606cc28f851b076248ac3c088c7169200741a444fd89fa13bc27686390d861afc7d08b9f0c6608b27d0c4ef09da3af40d18fa10c66415e4ce856a9f43068c82b4ebd843200140d191c88c7313f427684ef0c72032410c80050616482a31cc4fd09da13bc31c86cf060a0c2c38d463989fa139427684ef09a2170c2f385db1d5e3e2c8fa800b05222b54224864d1042208c6ac8d1f0ff232dc2018495110217ec75e8c1089fb3e8431c84fc9f434ab47d0830b061a486a7d0d2ad04321b542b091c88c7318e436a8777133a111a365c01904e118e6185830d0d82486c31c80590a264aec133856a8c73342c94e44fd95821b441c0c3050616048e186871a8243282431c812309fa259c09086750936253a090c6390702258c27e89670246048408e8a09037a190c36586d50bc6178425583251286032c78382b923151b2e31c86ca870318e427e89670246125409081bd11fe047447482911412189c1c08fa1093619344a7881b0cea122c6f48a6d0e160e342e190c70cfe1642863c6271c4513f631c8a09070218e40908a09023a23a427e89630cde06f447f82910daa170c7d0864d1042356481b84031269048e0908a090c724a2c4b3812312c613f6898830b2581048e091863902424a2c7d081bd11fe0474474829103fe193441188251a3e1bcc193832f029e13f465b8934824718e40908a092516259c091894f0cea06f447f811d11d20a44168924f124a085c85b91e102260c941f883ed088e122c86384bb12854b4e16a92d196b620c43a9886e8247048c26b84fd251718e40de88ff023a23a414886271d4113f631c8a0902423e840de88ff023a23a414889670cde4a2c185913109fa1b52963c2d3065d4a2e31c81211412259c7d081bd11fe047447492c125160a4431c84fd92c6193441286f3104235640ff85c3206e13f41978d2d85a63f1a091c63902423e840de88ff023a23a414881231a5a2342960d13113be0c3419251f39a3e30e2091c63902423e840de88ff023a23a414888ad0c52189c78389430c9a206c4118a390f3e347c20e841b08ee141c28281230752052c37e872f01fd3e86224845b1f4147c633b82ce824306f431c88ff023a23a41488a090c4e13944a7812112ce46de24d8ea185aa2f82281c45b0c99048631c8a0909da13944a791b711a2030c090849712862c8c7508370824318e40de88ff1412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d863388675062218bc9b881f503f215ac318805b05de160c43d82a5091a09b421c9360a6f74cf433881f503f219d431881f126f615fc310835f0ca2010c9bc831104da065c12080c3270f247c495938591ea460c46353838c7a250c4748959126a23fc50c88d0a6fb25844a5893d12ea3a2c8a5533d8ce218bc9b881f503f215ac33a866100b60bd419f933d023a4df426887950d6220fc2ad8a9526fe4e0608e8c8512914dfe73f8922a6fb0bbc43d848c9d073a0c4ba487b86b60d7c004887aa6f70efc1af525ba4b625029bcc04100860bc29b8c33106b54c3e9b6934526e215fc9bb895f12ea25b43588595261d4dde73c93730d6220fc41e855b14da1464341937585aa23f29b9c961120e25bc741899113354dc69b69345262a2144358935526df3fe441f485192c2241c48d88f11d1621429b6d343123619044b4536b85aa20b29b4cad116d14d9e08e864526cb206451686b112594d8e0b9816b1b8612329b0c25f26bf1b8432d535b9cf24d6c4af535d823a18fc48b535b8b2a25b29acd2530c8d4d5e4b992fb823a25844b792fb12354d564ac9353973a225a9a8c90d128a250c47185c7188d4d163329344a69f306c478534d92524d2e75b8646a69323c44b98907052225a44b989ad12354cce41f855b26654d1e73793458cd225d29a1c63d0c7e244a9a0cd3d12354cfe226894aa67b4c7c4b9533b8cc21f5c51686b10f294ce63eb89c9145a2084358864712e54cde0b9816b09194cd609a81169f773eec81753338a3e248a28ec51d1245004e0098644a66303d407b813b01594cbe4b8896d11de24644b3932d8b8a427a995cd6712854ca62558940a64f257473f8970a63f25744b28971112e2b4473f4ca9a63e4c946548f7aa64b17444ac53239d721932990c64512c94c7e357883f0ab62a5428f864512b94c7633286aea6370474654531984161b7c31048ab823a22aa98bc2ab04814c564af896711de24648ef8904a62725bc6b38962a60b25ac9828946a6232c6c358530f95a21462986c6e30d354c2e1208247055202a2984c96d12ea25c48a4895ea60f25044a589452292251a982c4ab0ec94c0e4858915101a244a980c9051206240447c88f725ff12ac85952fd92060474479890111fa4bee1408f4ea5f30efc1ab52f7823a36b28c6d0c523194bd60fa8316a5e712f46ec52f192ce12844a74b258c5e15cc59252ef81f2386401452ed851206ca975c67325d3086c1674b75823a2dd2973c50f08861104972c3ef1b2105ee0bd850702b6037a6f9c11d1be54b8617385b30d39446610991189e4f3c9c6e184909ed70474219842d010611247b58224a5bf12ec64c869b14ee04dc0a092719e4e49c424852dd8af6482292ac21319b9478631a821500351f1e7b889108c7718cc12246378a1e478208ec63b023a18dc485476d93e61c8a31cc0c7088d18de08e863b0f8e244422b8639122a100c3b686371236495431392dd06c20dbc1b684fb09de4b8448c859725c62374972864d24a64b7c7a652e5903620845368b1713320e0c479833f1aa14b8e14b911ca5c30db4287866f0c6a42ac48452df8a1e0a3414b925311e6237423081910ae21d02589cd59162e17ec5898382a5bb115c48a8403112a190c96c84fb029213bc22380b1018205a40b788c524a64a6c0c2864d0b8620844118d590e56347c7d785fb01b614342858597025a12544db891914ba2654269890ea5b3143c2f291e18ad6158c2b881a48f8f047431d876d0c72245431b891b24aa189c3e38273051a0a5c92991e111e64b6424a92db121a3dc424b8919121e19bc272848f09164b7422380c11ae601ec1cc8812a5bb0dbc1b684fb20be204a96cc11d0c76237422b8639122a189c5aa891925b2309c881890ca5b3115c31d811d0c72245420188950f5e28e44e48b170f9614641c5850d0b462c42881c461140a028c21783c513fa36ec5eac18d04911f1e22b863b023a18e448a84030eda18dc92a864d1042208c6ac872b1a3e2f5419f8345068624343e38cb70a1a13440c288c508c23d3621f844106de03046b947c78806165424a8895085a10cc2308083118a061406d850b02b6311469486e90dfa1f1c24e84e097ab18ec08e8639122a115c7a6864c9623060c0c291028edb18ec08e8639122a18dc48d92550c86179c5ea8de9121e1db40cf924f1222242c20184572536134496c864d1042208c58b8d1f0a0a142c24a8497030a24344628461085e10b404b833f23162c441c152d988ae100c146925323c223cc96c87cd0a0a125424b890d25b7118489552d98ab62ea294dc6d30daa19bc3724fe1893639823b6c63b023a2f5431b891b24aa179c94d86390c861b9431b863b023a246c92a85e717aa19bc36a84d10c72245446e81ff052e37a448788951216100c22b822f0c9a166441088231ab2347c81b8cb70a16172424e8fe085ff1db417f52d78b424b566bf8dfaa58324442ca8914a5372f7c484422f88ae08bc5ec4bd58c6e18ec08e8bd512354a662b585690a1e1622945c0bd088d4786146925323c223ca927c50f0ae215928f0c33f068a30b64868a0581463422363c83123f118e631b863b023a246c3638c2d140a18e427784ed09ca327c038890f00222464753890b23c237ea436c1f5034918e631c863b023a495431b891b140a176c0d281f510d9) (ReplayFast.packedGroup 6 0x8643da540992ba25c45aa896aa80f0bbca02c3c506bd500e22194018c6a4ffe1318310a7fb00dc1318442a7f736ec69353f982724fde0b58116a7eb431412353f38502191a9e6c16b091d4d8e1618634a05731b444b44898c8226cc0ff85c50b2e40aa177c2ef0a6612249e69362a7df20fc9cbca9519094d8e292939726c64fbc18b53cd8cf2017c0f88dc322ba124402b82bd021a0d449e653f1800a0fac8ae53ef8a4a018a8aec67922b94fb633c89cd1f1a122a9cbc4e5272d39b675184491cda025c21753b5a7ae25cc9da8646995f085465753eb80f6111a9f4ce8d12cd4f9e34284ab1c4625129f2c975129624f44b7915b12d14f8e223843f08c6152a9a6d3d726994d969b09364a7c34f5c9b0930125fe1ac441f8841152a35649ef93d1928e4f444b853dfa702191c13d9302a5ff4bfc4ba53dd84820924318933509214bfe4a58973127a4bfc4b753dba6964f6641089d5220f441c49253d7823a4d744b94ab38c622aca9eac5ef045928ce1dc833306ad0a4e4ba896712e225b448288d7052628ca9bbc44126ee10fa9e9c9250b96249a9e7c0c30192005c2338331087d4ece6f6848ca18f206451686af125912269b182ef0a4a4ecc188831500be370c24486710d42124409b8117043200da647ceb90c8d1226863936327660c540f8831105de14cc2928c8f06a60d5402b93cf085e086431a8489087202029e7c09d01360bb49e6c1ed0089323e1778c8f279715e49b3c56f2789323e9e593b3218e13449b1831503e207e402f82ef27361b7c310936712ea25c44b68c8f27014d9e2689363062a017c6e181f503f20c449c6852505ea0cfc9e793cd018609b431882190922045c02b933502660cc4079856b08924d9c4a393d1927225948ad896aa79b39ac982930112520a349e653cf85ea09cc49493cd823a24b4980864711322a547bb53cba766431c9b1831503e207d40fc805f05de3cf62998f3ca74702640404f3d89a20c446ba939b0dbe188479e931d842245c41364f3d86220bd419f827304be0a749c684671cd6110c98283611e7a4d9432650c7a6c64ecc18a805f1b8607c40fa81f906220bbc29982f5091612343188671266a4c74217835306aa376402b807b021609b4022827303da0b441768a49053e112419f844727460d849d48f3d0c9a208458b93cb218e24ea9e5d38d105a4f262cb89269e7b24e4476896b11aa00747f58f3d070d4f1e2cb896ea76713949d9531d8c624ecc18882ef062a017c0fa8dc3091a4cd498e800900f609b413986310a660cfc2238441089219541ab837126f215b412393052602247c495892905aa01b2982c629023a4c144b8531d862a017c6e1848d266a07c40fa81f90c6214cc292833f00ae045c1988137048e15ac18882f5087e111c224825f0186009c0eb931d0af24f1649593c3923e2474492915b124d4f0648088ff11ee456c47c53bf92ea18f44b3531d925624b4494938b0c8a3ae44108819152a2c5c516900f263a3ddc9db53bd80be0c3a9d9c67505de149455953978cea2ace31a848f091601fc7c642ef85de2acc33c8f27022a3e3424582bd0d420b0c9b193b3277a4e5c18b46b78ba21ada9dec67913414ece33c8301060a4ecc31a833510bd4ece19f84d105ea138c0388d73242209b408e93b29f1b370c199805895670bbc9b182f5156619c43508f270d360b4499a81371f9e045c6f684490c9e01fc7f2848b09a21b0c9c68315062207d4230826d04e624b49d486b1107e211454a86f30c9a3e3446a53bba25610bc013809d014a075c02b818d069e01129dcc21104892a8e5518f34a75f4ebc24653b78ba223fa9dac91b04f6241a9d9c273264d4ec622b89329eab04747aa53a789c64e3e003800515a94dde064928695674e3c177936305ea0c5418881f903ea4e9c55986e126ee16042c193ab88be0a9432d53778dc213449b0833f26ee117c55585772756257c4ba88ef13d625b29d5d3731cf2249c28e87d7145a171c359537789a24d8419f9309275610dc21c9299252e4ea49bb53aba7563c9c9d7d335085d4eae268833f0c5e18c42b5843d04da09cc9d4932695670bbc9b1938f062a4e9c0f881f900be0c4417a8ab2a67711243224ab389a20cfc9cd93a30c421b7c6ec857f0ae6020c99a8ae11e4e110c05880c3267625d44b388ef11ae24ec44b829508b22acc51d533ba6f6248c99d8e7ea6f74dec3ca536380ba4d8a9d3d38f05de017c02d81f903ea370c245848d0c5e18c49d393aaa75b09cc9cf53aba66a0c446ec833f0b0215ac198801b00f609b4139939f2753047449453a785de016c99a842f03e207e402f938f27454e962e88966a7474e6c310864f0dbd4e3e272938ea7434bf49cc939f924624a47a78926a73b0aa4121539b877e10229c7c675267b3f9424553378aee436a177d33d27360bbc99b938f0cf20bbc245539ba67a19e41778491022a0b0c9cbd39700ad4e661468275122d4e5e19a8634a6730a044865327a68a4ce474186b1107e2a543239326a72313a4245533da67a05ac43d533da67a0bbc9c8848ca72b138c003539392c2252c4ba8f7112dd4e460b9938f89c6001c1ad533d85de016c99e887b09214e36334892ca71704744b2863d12e54cd603b9334a6f718f449253618cca24aa99ed33d26f64d829c4c95f175225b29b8ce790d05)) (q (ReplayFast.packedGroup 6 0x51ec365c63109c6139c21c8ebd0d9551ee27184e71d7a2b526bbc93d12e63a0c08e89c908ae35daa0bd41728d92ee64b0897517723a0aa0bd417078a500ca0e541793420a4ca0b5477a7b23a8aa0bd4171fca0d6424680411bda51daa3ccb6912454ebe21793af00ee0152a3bd3d7088211248b9547590362a84a39c9231cfe24aa2abc82113aa3a3449241c58c623f941ac848d00820efc6f6827104d607142c285590aae068c00c83f502220012a38c83128df31ac883546d9fca0d641e2848aa8c729b4a2cc2ef1255505e1ac80411fca0f142468ded0c6234943188fe506b2161402083c5091a37b4223855904e12ce625d8b38a61f001408b519b8ab639fa4d0c6751fca0d641e289a08c1b466c49142ef9786248a149c2ef078a0a4c33c860d282e0ccc19a940d261e14cc1a985790ade1bb49b1946328b20c5aa35c5c70ba2258aa31d36d0cf2125417a89bd008a4d14086814309264fd49f284d10d6220fc41e8c6b14da4fa4a03cb5b28814c3e1498679282e503419a83310666183417783c5067e501c21584250976489ca31936328aa19e437681f903ea15ac3708583261e073432d530f8cf20bd49fa945b261e0af42688492a8c70bbca039227052619e43069417066a50341989463084a5152a31c57f03e218d4a2e82baa8ab40bca2a8442a8bb084c0cc53e18af20d62306c2930cf20bbc1e2941706660cc4a06945d0a664f844de82e31932516c003860d081a1b8ca26d4630d820fd2306d417052619e4a06945d0a660bbc9f089bd05c6516c00383310666138c30653e1a82e51741a98533052619e4a06833506620ccc17783c5289a4f82a2dc1f103d94d8e33c946326c54f8633c849505ea133c0868143028a124c9fa946909a2518c9a293d725fe4c049f086b1107e21048638a951ab24f7a306c67909260af40f686190c195136a2e82ef078a0a4ca0b8333066219e4a06835328b6133c0868145289a51a610b82cca8b719e4183945b000e0f94a33c4930272133aa2ed417066a0cc4177945d280e10942c09465a18e10faa31c30709d2001a9b1d3630925518622b890aa8bf244413d88fca8bb0bbca0384bb0526505c19884250cf25034a2483350dda513636f944d062d2bc65788e8c8c1b495c0f68baf0c1a0fd4003545b860e0c2400384e90bc20fd2a2cc67903e20aec31a54578af60d62a2ac4e31ae5505e1779403052619e4a0b852528a718d4a28c21b15a9513e2cf8f10a89b017c9cd8baea81b05cca06544b89ca51244f886cca893139421f53f584264fd2a23c16f1ae551162cb8914a84326f41718c9885770aec0f65411a18a0b32a01c425167d50061208249042a02a2176c28513590a4ea00852505de5044176833106a65114149856f0af24e3423f84d1092a0bd4a01831108c634d49fe892d0d62210c68f9421125e2514a14cf171195508649393ff990224729fec6291e7a18f44a188d1192a23fa79ec94b120e325446c4293a88a4ffc9c5938d28020bb41a98331282205cc17784d10a66149424a82f509c6001c9cd81f1052626f418881ed27fa1a5c2248baf1e7a4f864a38973127225ac35893659576320279ec645103228b4358893d191225ba149d411288a4ffc9c5940105da0d4c19882ef09a214cc1e2849505ea133c0a18f3d285215ec49493e126ca4cec1494f3da8020bb41a9941102e6138c00381f103f201c4a228f3ca7ff5004176833128221494863c17309c601c400381f90ad50bb6a0882ef08fe500429290c7084a5114176856f09c618d41b893ff08850bb6a2282ed05de431c25d842508565004a088533092a0bd4271939b06e250842c38311052750c44c58292a84305cca1042eda80215b4a2282ef218e12ec913941102e611fc299852509c601c49ea81f903e215ac0f691e105d951162729410a8874f243405433842a2b52a08d40105de5044004833306620d4c9fc84930ce250cc9b39442a86b50d44a55443a7f2124c33a943d062151065be8900a87f170c2b5543da79e111aa1dd42d099d50e61238241053e02a2a19d41106660bbc00493f9092619c433a863128020d4c29983c505ea15ec2b68579286550de418882b152a28b432286af12e550d644b8942a867133ca14942d82860514123541185de431ca08942ca85f15bc4958925124e2474a178b7c852724a47358292a8630a749dc542d86221094220942b8192005aa14d361124a24a446f892d11ea174414889f9145e397aa08c2ef218e109425e94010a4a19d4a069411285650b4a14542f95ae2032a16c675281a0bbc25d94010ade1b9418781f90d9950ae17794010a4a431c33a940d084a12f42b69429a85210faa08c67506165042a14c6750ed218d46d28492a18f2cfc1774293a7164e3414986451036431c536868127a64f1a897c299225d509e14f93b8a8235044a098634a84b05bc0b58055043202029fbc3c506be3f941ac84bd092600249fb541f878a0d7ca07c425087d5006a0f82ef078a3ffca038425088611fca0791512801508e7ff8443255245442b55421862a1b7c5d7c1f9175d507e1779407084a0f14a0ecfff087d506e3708aaaa83306842b55173924624ac8b98928a81f139433a82ef282e0024199940ea82f0bbca0ac3c506b1504e10c8058a82350346e18005281f4fe4249540d80ba05ac6e18492a817) (q (ReplayFast.packedGroup 6 0xacc248810b10f95276327949ca9af221c3da54d586b619d42928b3f146614cc7e58041056618d2a66c4ab12d9532e2558966a98f091c12082ad01510ace2488fa71b49071615981c509762cfa0e2c92929960714a6382b3167e10aca0185330a4a0a4c08e8571092a53349139433048e18d40f1847f088210fc2ac855506de07ec43c80c70459532e14982b32806531ca2485551bd1531ea6382b3280607142998b3f085624a425e94caa9a70d8440f54cba7161254a65938b092a50cc123824505a209cc323881b14da24aca68ce6f0d09533ea3e8644a997532c32286471cd609cca4180c31e0a415407954cd9d72191ca65c81b14da24aca64c92d20b223d2a63c293056652bea018ef4a8ef2d6c47a4ef5a89237a41f8837089eb0b5447a44f380aa1c6a159c1c5056613cc338869b09ea15b43714a2392524e3408e892d124e237c47a85c705223bfc268848a89eb24a4159938b038a13cc338869b0d4213d41aa8f271b7604dc6f686e30af63ae4496938d0c8e249441085d113aa3bfc40f84d106c2111a27ad38b271a28cc496867109161344a6244f385660714279856d0af613d4511892927164f6c96d8e6b28ed288e27a81c509e615ec2b694af056614cc494892d14660d5c020938b26c25314268848d266a37b46d284411446112477a54c59ace249277ad3d90c9513d615981c509e615b49c5857b295e4d842998293067e5314a638929123a237c4958925125a23d414884570ba23bd4a40881b104213445368b171e0e231c79a84f516b5531e49482b3038a13cc2b6857b052614cca5794c5125a4e2c96d8e6b0c8a15b42ab54c5a7160d5ca6284d109c60dc4a63892d1252237c49288f505221744a4054c780820844a63829f08ce4de422180c92871531e1088eed192553161ab8041146612346f68da5088e09c41b8805f034d530e2e8896700da250aa60d38b12523ae4323882113aa4e2ca5dcb8f124951be5d58d7304dd2e262e8892489e752bc15981c5171213cca37534d87de0dc2306c8211ab218344954ab3a69a24ac410891d125a1eb449344f3a7ae14cc29284f30ae224b4a5d8ab3293224a2a5dcab312524b6c9298e6b0c992acea359361297513ce9eb9361125224b4559934d1256206451684f295674b6c15b92531cd6193440c8a2d1cfa1344559824508524792a37d46f06ad1eb62cb87aca97f4d849c086470c8a09cc75293dd050a0b447118914a8df28cc9eb93610a6614949bc930125fe15c4a3593d128de520c32394bb904220646ac8a2d12561abc17c9302a60328cc9eb9361125224b4a37892b260213cc8798908a8df4f741398647103228b473e84d1091a2acca44532d92de25cc4b488f1265a246aa05d46f107d2e26a5782b3038a0a4c5c485872856502c6924b898a4a0a4ca1594bb17124f54a098270a97b09cc77f54bb8346015c10c8270a973527c49554b382e252caa5bcb171e6952d60b48446a96705a424654b1a7a61ab2a57c05d1b86015408884e70919529e60e89268823104438644f39cde3ae447a892d1212529c16a82f909e504ce0998da4a95b0a3448354ab84220a7412054a9826e3692a53ce6f1cfa24b2a52c675091e12442748dc2a947009c15a81d6a94326cc493460d923a2494406892685670a4c272860c81df0acc077460d8cea1832a4fc4ab123d52766e1949509d21b4aa0bc1ff11cd276e4ed864690eb0adc43941c5838a2ce43388875282e4c32a4dc911122e452448a5417838a2ce42729416a933520c3235481a68e3bfaa3fc21900a939b6a358e6ca75f1394306451d8c8a206c550851ca75b179c0cf856a934301ec00b460d8daa525424541c590ea0a4ca4c941513420cfc1ad81c5267a3c9ca4b84d102da11241ac8581008237b46d2947f0c194e860c68240a6ff01d400b519ba75a325a736d37f0d591b2e8cd8928839b24441ba8914838b0d6c4d0833f06b216040e284d1039a1124365860da6124f5c3068928839b1604217804109ce138c0e693d7125239b4929912b1df34e6497e41cda53e520475e8ef8838b0d6419f89a11fca0d6c0e293af08524f5c31893a126f2090c0e68246a75f4ebc246460d8c1a1912a4cc8750b11525e99e8f271a1610baa4ac3ed1b85524e08e8efea92319d499e8f27085e13ac99a548f85f22422a46c44300ea2b52a45c48b1a161242a44d335048d4dfe41f855b26fd521e00b826a9a1705b499a48759a162ce4a0b84d10ce226849c682931fca0d641ad849100821a847428ded13c201dc03f8fcf0892521c43a8575193521d643a8273125a39f441f8a950c9a24a2a43d47f0b0a0a74a1881bf04dd51fe31a855304e1505e338933c95e32bc473f519ba71a466c3234e6da8ea191a306c60d1035342ea0b89a10526342c19f8fe506b20d6c02083c523aa3a146f6816d00fe51fc271930f259624a4a3a8e6ca8ff51fc2c28271290b068c5c44d0b9342505c1498d0aa8f7248c73f87d71416441a92dce7d107e156c28f925aa337206c40c8aa1145a1ab449185d11cfe259a363d19b0d8d342e23f833f06b20d6c020947b0aea4e2c685892928ea3a8c32384491cd644aca41c281273223ca685c6312902486421c8d0aa90318c46924d0b88fe10bc27184e706e2110c0648d0b250a029aa3dc58528f651fe9eb9173125251f622b891ca8f7) (ReplayFast.packedGroup 6 0xd442c384e3008a001c1018c4303f60b44862819d0a9e520ca6193e483331b7c0cc54f395ee244298fd3b70ba20b544b3528192e224e48aa895ca1e312ac8784c43a9e607b20cccc0d06660cd433c8fa706620a4c62185750332084c16390c505ba0efca858e7a92ff0a044bf4e7b800e082ca874199988615d460683330cf212447d38e7b021a0a4c0cc8e391886303419986791f4e12440868e7b0aea0a4c0cc84e3000e177c02281e3273618820ccc199066a0cc498f8045077e1bb4940950b8bbe53fe31094ed83de15aa940d281000d4c7e19a931f000e0b1c10b9281834a53ea621cc0d066619e42488fa71cf6310c109938b268a19e42688293067e16142718007040e0b1c16890c529da53fc1df834f0c42170c356883f107a2a545368645250211444a094eb12914c7e10281ec98874e2c60683330cf212447d38e7b268a1344149833f0b0a35dc98f82d1243a53b427180072736081c31085c317621ab477f883f107a09cc54a8a6d03ae009c621834f27021a14a75932898870b4419f835f18864c9a98fc33f1cf635dc2c2938b268a043433c84d1066a0a4ca858045077e138c0318007040e4c7c310550b89a20824a878007058e07b410b950aaa1f0f941f98620a64f53fca76938b268a520c9938eff2a1b1744a66550b837e07ec98fc5c3263e520c77f4e7b821a19e42998351008a138c003820503da0b049e54c0d838a4fb460681c50cf23cbc8ae8e7b0d36193c56a4e7b838a39ec60655098db6223a789d34529fe51ac78986ad277e18f4a7589589e2720fc41e855b14da4dc49c44e7b89ca54249a28f2f22ba134419f8811001620142cb950b1cf62a843fc87ff1e25542e8ae88050a4a15bc0318dc726da359aa84d3451e5e13442b9915d100a371ca83c63d1acd54161058620aa070a3417d8d291e221d240c191bcaa03174447454ff92c253ac4ba54fd8a3e2562a7cd46b0d5953b64b894eb12b9530ea618efe8a9f153c48b519da68a520c323881b1042206454a8a6d13aa28b48ce946b0d5e1514a66519da68a22f44b4890712ea53b42a251499d723bfa2a7c96b0a9e25c2606cc0d038a467414993ed09a23cbc8ae880f0fa6371c8a4811d09ca20149d7c5d10cd23bfa8a4c017003209cc13d826f102530360e2919d29f245242ba8fe522ba0cfc40787d30f761edc08e82910a3e27246065149a9f2071433c82931e4e04549d791489bfb30742e38dfca9f70fbc1f9856aa2930cfc9f684d1229153e60e28679233a0a4c292856d0ae253ec7938355022a043402294fd29f20b8c35054f98cf253e49f654fd8cf24ebaa7dc1c50cf214942b68a3322ba122c27294f0a9f313449a286ed27ae2014407800b1d6e171c77f54f792c223c448391df12354d069a0896ea9eb15bc1ad54f3837e07eaa78c05700b201549ea54ef92da171c4ba54eda9da47544b754ed8d563ddaa6fd2051229533617c8912a90f24d45cc890aa85f53344a251d585aa388a8cec1c50cf20a4c10994ed29be467422f81c50cf2537c8ce942f194e0cfc217912b013a47542b9857700161edc3fc87bb10221f142d0840308b22a8c73d51d5a9be10bc04e912b038a19e48ce942f04260a4c7f2835928da47542718371290e152c221535592220be49aa519d838a537c19f919d085253bc7f2915d0892203c98d87baa9df14cc8dfc35527e946760e2867929be10bc04e919d28a649dc54f519da9be10bc04e912b038a19e46538293067e53bc40787bb10221f146e3919d237d0d76109835ca293203c3dd800b22922012a77c2130cf20d541ae54ed878a0d72a6fd4df06b553ae73f899117893d6e4a188e31eb6243298fd31f29cf0be448b54878542521aa72c5c712294c6698c80570be54c6602b9318a9bf071433c942f8a4a2ce610986348a9f1994711883118d62a544d993f312c90d7686282c6838b071443e854f0ce22ce434d86a10c9e50bc4f0949706b951ee49188df124a477c484542f838a153c338887d16721a6c32786a11b760ee4a17948b1f9d153e43e854f038a50bca3d85730aee3f941ac83c529be539c32a94e5125a249c49188df125637bc47a890905aa0be445f54e59fca01041e282b3052609ac6f694e523a9535ea6b94e98c7e2422a73c42f291653963ca94e3924e248c46f94e18b8e06f2a6fcfe506b201041e282b30aee5374214865510e5537621794db813a2b52159c631056553661ba8922a9af4ccca5354d5834609a2a3dc87d0a9e0cfca3d892aa95f4dfc873542f86b621f60e2887d0ce250bc25d92df0c9e4ecc217542f90fa19c429985251f962cfc5198041056600da43ec1c510fa15e424a942ea95343cc58453b3a9163c9c6e18c9b80ba4cd243ec1c50a9e15e42b7857d10fa4d8449588df124a24b449388f50b9645f243ecc9b038a15e4299854f27665354a548631295e15bc217912b014a21f427384e323c60dc422154a98a663c9c7d3948b279652a42178655049153560e2856f19361da46e183eb205d52be214865504894f2e2928634a7670a849dc84292835326e9e581c490fb4ecc220454f838a0a4c33a887d0ade3f941ac835b00820f14159948b0c6a10bc2a794ae90fb535443e86751fca0d64a36804123aa326c74254af8c9e1b3aa4ec4e50da121f614994af0cea071429286350526535c77a8655293a)))) (q (q (ReplayFast.packedGroup 6 0x11fc26882930ada4e2c16594188d970814198819909a2125419f8353084a12ec365936110f6502408e944928fa218243dc6cb033212ec212820506a60cd4198847f078a1254a2484e709a20cfc6068443018618d41328e6b28464e2c43d8928981b24a49eb9475299d21ee322881b14da0bbc44288d68d97066425d820506a61094198848108fe134424a8293067e0b3c10b86cb26b651246bb930921d6526a430d35b1aee4c246cc8ffa8d970a4c0cc847f09020b3c10b82130976109410283530662134419f944905960b4499386df20c108160cc8293038a1204a01847f28a20b3a0cccc0d00120ccc198833503320b04102848d27da48e443093670d9621ea91cd3ed10c215e45594e6da4722412430c331205d1b1e232912a858319c435084911f4e18d41608860840b1394363820509a23034199819905264dec9ca9367067e0d7c02082b3272e15dc983936127263c4c9b68e6ca72f4d84a7193929e274d6c789896ca72b4dec02d84d1066a0cc4004833f06a6117c22193950dc2196c84482a501994e569ad8583272a068c2b585c3123a249ca398aa10ffe2f6a9cad4d712594dee27184e7000d4cce273930588be5152980c3f30bdd1b1e27286c6a47324ec4a488ef12be286446b46c7981a0ccc33c8491021a08142688199052648e4363930126094c1e1528c52a60b19e42688335268a0cfc9c9935b268a1bb431a82131d0a53cca6185190c7e2724479891910662662980d345066a15bc9e586ed27ca084c9b694c3107e20f46358a6d27d24bfe9e082d527cd48e619986791f4e4e528b9c4ab12193c4e49d89492472257a742d35b107e20f42ad8a6d0a32257c4ad91d511f91b1e19a8331067e0d4c1a780450d8e15dc10184cb18860b4478946c78b0618d4160945d03da07cca7642058332081433886c69cf719d48b94205981a0ccc1029361033215cc2bc84d100120cfc73d835f00823a14a52849126fa4dec8cdd33327dd39ee0cc845f1cf545ce27484eb0d9e178c0034e7b833208142b9857909a20cfca489497125a4d849bd93ef15a251ca559c92b123a248c8aa891e840b066433c82050d8f1b7434d4205833215e41028c0d066619e47d38ab3066a15cc2bf833f26fa018c7ad8b3926aa1b1c98a42058332117c60683330cf21244086834f008a0cd40cc8fa70afe15e41988204956713a4a848006840b19e4a2a8635040a0b04a2e81ec83333034149819922e60ccc245848d0c624fb40048331067e2acc2c085892752111c21f94b310f611848cd80cc95670ccc24586750ce218c49f6848d00120cc419f853306a6496c223843f279e52cc2248e7b156615c494cd3d10c1a19128b9cc0d03320ccc245867127da123419892990d964cd443d842f08924ea48b952998666122c33a863127da123419880090a660d4c2b6857b14461b2c73dc8612911288e9c58331125250f49ed46cba966295228ec59b1245066660683330012066428e867109223e9c43086a08a3b066460682931446198433a86cb1cf60cfc268935b066a0cc42c085891aee138c2738007033e15ac2e181f327523fec356851d107e4e5c9834e7b8cea18c433084d106620ccc19f853306a639ec2b8925b09c6139c003892925fe4c040d1929904d2170ca5e5301a5fe2acca61883f107a2a5453694bea4b7047498289390896251a73dd38b27ca4f44a3594f91dfe20fc41e884104e62a545368d59270219147358eed27be4f0412082d127cd1b2e60681991446198431886751cf60a4c36f86cb20c30cd419884e309ce4e6ca8580068d970cfc6bb84d1271624a436593ef04e620fc54a86451cd63bb4a4192db24b53be63228c851c9939ee268856d271653144964a2389ca303419984910332002474280411f4e0a4c5118e7b09a24d6c9b0833506620d7c2c08589125a138c003819f0ad6170c0f993a90a3b067c19f8ffb0a3a3bfc2248e6b04e6110c9dd80c31df1147628e8ffa9cf70a4c606819906663e9c19a849100123a14511803f00820cc41af90610aea1b7c73d805f0bbe4e6ca7f5061a6c213449c5892d12524fbc41f8a950c8a1124a4b4a2380120ccc2488fa710c20cd429983532a1a41842b893011b2e288a830d36109a24e2c2c384e3000e4f949e8946b27de520441f8273152a4f7432294831cd60674830550d89a215b49c59419925a4d84a6253ef97121ab29b9c5952473171c63f4199981a19e4199849103320cd435082c1006d3fee4ae896b0b2a3fea878c6a1069e48e22a7c647103228b43348eff2a1a1ac20ccc4e5181a0ccc19a867909223e9c2688293067e4d140cc854f21e24d6ca0c93070b124dcc94f935727ae530c9f78ffaa6e74c249ad934526e61bb49eb94c31df235bc7fd54198cf20cd4a0c86ed27ad50668788589069e0cfc268930926b64d1419a83312a220b44862868326e620ac51686ad2986170ca0c5511821a0d3c02290f10b120cfc268930926b64d14149951126ae4a7c9b9551189a254447fdc95d12d63fec28c55118cf213442718007033e080c0fd82c70b86085c77f82131df143c633c833505260d4c2b883510dda0d749eb92ff09a254444b88947122e25ac2cb85c721e154469eb934509a24d2c40c8a2d29871ac460e94de8a9f06642c0938b181a0ccc33c819909964d14248810d1f4e1344149833f06a6) (q (ReplayFast.packedGroup 6 0x28147358ae70af63aa498c864ca83312e49fa5319904227540e28213103e0d8498c93a9822a4ea44e65319917606642bd93cf0a7a064c913848f0916043498c41c59176104c9a2938b08d2071445a89651d1a359c3f284d909b6104467541c591762b9c9a2857b2716066475b934b10362a94a0c893511fe115ca11848f283e0712a11d34b103228b44898e29104227549f4881b14da23fc16c88231a3e12543408f49289d507e4e88d08a8070a4c22041c5a7164d2c41089d527d22064516881b14da4d140cc94031f3e0d842198495038a1a12a0ccae7212e4d2a573c0630a222b9ca07d2ad279d502610d8ad8a807152c22353ffa42e14f40c985e9072e203a9fed0951b8d4f9e1b9850ca7bf35dc6f253dd8186119a9edc39900b14eee1cc80069daf010c76b48bb8af6066445d89cd0916123c3b4810d27764c6429e93cf8526111a98cc193008a0e541cb83b726314eee9a2938b088e10fc23380c32656252c4ba8907276a12ac7af532ba65625944b88903122e1744a5448bb8af622ec10986350a224ea408a93098526006c22348bb892a4e2c45d894b12e624f44ba890708963d7c32248bb892a4d149c5930927760bd49938965128e25c448188bb0ba250dc5ad53279d72323c40c8a95145a4c9a9ddc2171ca20b1a984c49527164eec4b2897126123a329ddd34526554ea624983bb28214e5e84a87289443288446c53679e560b1a995cc8f103228b475c8a95264e20844ea854f299a1aac2a253278d5e4edc44b88ad1eee259a990cd730732005a98fc96711de25c41768918a6272594481891721e6225a91cc1e705e542864098dc7101e0bb43db4ae78ed22b9c00d41c5903e53340e24d4783ce0b2a149c511002d08165178896838b4c7c6d6419983320f1410287e9038a15bc91c8bb8838b0a4c3f48205038a19d436a94950bca15548e1819923d6288ca01843e9447001c0898492838b06646a390a114460712850c1991a8e12ec1e2835f0332351c4de82e30fd215b49954d478fd208140cc90a10cf20714198941f0ada0d4c1988495067e10fc2248d470c5204744a3896b0eca25c26a3c4490ada1254494892b1a8e249a850d367040a06641e290a11ffe503a850c19926ce0d4c0e28525084a514a3f4d0a103320f143f4835e90fb19a45b1486185aa240a3f4c19910c21fa443e8a23840a0cc426083330ce228cc24948618fd221f419990a1040a06641e288610cea519a430c199078a42843f48a2310c212549c69299925651c4a21514d9b7650e2511c1990fd221f41998a230982081433884931bda0cc42234fcb925a24945cc890881df00a40774a238fd221f419890a1040a3f2c33a8a23271610fc224929894473f2c33a863121421fa443e8533040a06642bd83c52876288a7e5c7e910fa0ccc10281990662124c09c8a339bda111a3f4d0a1040a06641e282930cf23f2c3f486d114661b5ca3347e9a62606644de8fcb264e14cc29290a1040a0f141498357066219e4171944900c600dc22486d50426170c0f681fd0fd228a608e89650c82245a3f4c7e9229a24d49908403145145369cb8939122e100c8a68600a72f269c77c5395880624ba3f4c96b12c62454a4187e8a6cf08140cc83c51466519a7e5c6790a661494850820503320f149b38fcb14660cc4376936fa7c6124a9b3d32703324c4c999c9bd05c64cae3718c98a64f19e429990a1040a06641e28a33092604e4022931305c6495c64c5313a14206641e2867914660814a3353098fca27545368821191e4ed482c8902a60f04ac37e525b83f6001a7afcf5f103548e67ff902ea337351c0055147a40620aa850c199084a08141e290a1283942ce4b38b99123142860cc8425040a0d4c0e286791ff6124c08a84458036005c2224ffb8ed210fa726c493059e086c7c64bb98ade0d7a430c57906bd214642b84ce840b2ee4272820510a20664240847f09a20f1424a829306be14942b7857d005239344de84c110f641549c68ffb1a6a30d49fe892d29f2210c68f8861124d4186a14892e9ff724b49c68e8526da530c4218d1f123a32049954e85a6da4c4a726c4cf10ae4d9a5dcc1990976109410284e709ca214423f84d1078a125419f8e4d1ffe0d648a88443001218d43708bb89cf7100c49d4bb9a68a196c12d80cd055a2ee474294c329e618fc48a90a1123139360cc84e3040a11fc2b793cb06a62b840e293330436015a6ccc8e3037a250261bd4e3125921869ff891e90a308140cc848108fe13441e2849505260cfc2bc857f0ae64f848a8835f0052002421284bd085612ec43084e71d6618d44288d9916be033482a8c369b334d144958bb92992466c418863d0ab653f2428c6ed04264c54165885105a253ac9aa48618db639ea102c293033211fc2408861137a21ec10284d1092a4ea4494892719122472365c6cb1df2206451694f9191224f26bbc44d1c991b2e4b78937128a53e42288b1a840b066436583c5040a0d7a606d36f27dd0816102856d27162184149819908fe12044de887b271a1344a62820510c20a4c0cc847f090226f4496887b85c60b2a102c19910c226f410284e909d61b649cd80070bc6451a430c6cb0332120423f83c5092a0a4c267814510c20cfc92d82cb124e24a449590b3123921860cc83c50d960d7c2728199078a1b2c26781450902) (ReplayFast.packedGroup 6 0xc1c1848da0a1434f6c9c8509389ca268a7c2c9170cca2d6c8cf88309ebf3d7c3234eff89020b3a744c4e922d5368600390a09acf06fc0cc853d1b422ce42bd81950af6079c6b389771a1a0bd436183070612428431a800705860e642494da1833214f459c857b032a15ec0df81e103ce3b5c4bb8d0d1ace0bd418383092142001c2f083990c420f8c3ee4d679a8e12044d14c8fa8421a6a0e2c2e3137906fe0e281bf26664c3215ec66922d907160df857b038a18cc2888527057a20146478805022a2b9c16782f502e64d2418084e31ec52b9e4e689bd05c625da15ec1c50a4e14440df857b057a485c5738c8f994e446425d937f012a119c9734ae78cd223b44b2938b12060a244eb891715ce2b662688d6694430bd416742bd838a149c31981bf0af64e2c15e8ca705c2446424a84bb0482020c6bb82730c9a20645168a2109a2120440b82f5286a46e43584a218a222b6402c8115012a124c15b876925590af60e285270a2218cc0df857b2716066475c82bd09a2138c510869b0d42185417282e3008a0f2c2438c8f0a9e0b3c1818e3c8a9f3ae42a74c8fa75e371a510c9bd097612041718d77059e38cc991945b104200149fe42bd9d7214443198a2115b22734350848f0526371c00c82bd13ae09c427b4ad99b2212fc68a93ce9443017402f8059022a124c3b482cf255a0c5a0e2c1c5037e4e2c4b9857b033214f417e8c8f104227544b4819503ce32644bb86150c1620145108e9715b128860ca81e712ee201451082f526920c0c1808f6295b30e644c683f4838b06fc0cc853d05fa15ec0e2896511da240c14489d700c6245a4ebce8d13ae34da0e2c57b037e066429e82fd1d724e2c0ca81e70d4212ec6bb9323104227544bb81c52126134484784811d2e001c6a383010a9d25de10d897685fb329c0c989bc838b06640df853d0af606540f386a1193212ec30a860b1aee4c8c41089d5212635dc9918819145a06540f3938b038a288417a943515b2121416682170cd24c8c40c89a9145a206c5528eb90d5e2a3c9db8b850ba222b417e891295b34c8c40c8a2d05ea26a451183010cd21abc9db85d11d36244a510c19503ce07841638d47042e044c7c241c587320da41fa41bf838a4e2c9a281bf12e625d41bc8907042628842888527100a2b6440d86470c8a09cc99f809d04892b669e3896f14da1c2c5be8e89092a0e348ae4a21a71625cc1bc8907033214f40c8806326590de64b4896f0b8a4f1c1bc8a6d23a90de63f287ff1036150c2fd864506f224f245dd3c712de29b43858b7d26323a220dfd345038a4e2c0df88bb15b21344510934509a253e441f8a950a4e1444109946b1dfe19141398449048a4dfc9734aff95fe1aba56cd3a9215522ee0df81990a7a07140c885868d97489c21941bfa68a07149c58199037e144456c84d129f220fc4208a951ab222ec365864508924b9c9bf843095b318cca359345271646744b58971242e2b644e682f5092a36828cec63328d64d14855811515b2124c17a87690d5e20fc54a89c70c8942ae2889308837f42ac0e2946b268a4e2c0cc919d037e0bd4357883f107a2a54536870b24c625ac4b8859716fa4c642c85263a71619149ff8445a4c62734247848b021a11140225263a44e35da222c449072e11128ced34527161344a7c883f10822a546ac88bb0c8a1b2c224842d0a7a063c91348bb92ca24e44b5880d12e11b2e9a284d1117506fe85581c5033250a410d853d031e072c0df86cb101e50e4a1d46cb8d96123c24983bb24c51b2e10b821b09960434089804503f6507c9a2938b072e122c24a9227233a1b2aa1dc48f091604341cb8044a873489c9e85437892a1a02a14d429059e0b1c0869238a853066429e541f80b21042a01ccbd12d94ffe0c7853ca633125492dc38d091548467468962a2930eec26750ab838a161a7c2c1a924b535766ae89669a8f351c0ca4f69800a48427a1c2172155282617a82ca8c971da42234411800e35cc7a141c58c9624f42bd81c5268a0664504841312d225d44788973271611a427184e71ec6115c322881b104220644ea89a90822085c03183010a222b644024a09a716252c4b9933f0c8a208c68f881b14da25d445e84d109562822325c1c509a24d142bd938b0332192c7b48a051cd6288450284d10c8a20644118a95145a1cac68f86ad0d6217542e8896711d224d44688a511dee0a6c00e8f851e213da69c59345038a13445108d770c8a20644118a95145a347c35685d50ba2259c49a894314a2532c44d850702fa3c42325c64b144138f618080048c973da48a488ad12ce23a449a88ff0522115c3258eff103620644118a6d145a347c37f86b11c7a0564216843308c2020c54e88d0a29317448a44e3d892a1a1471e85069ed322ec510cd6712c922ee6bb8645103620644118a6d145a347c35686b11d8a4edc2e8896712861bfca658f68838b15ec0cc88bb038a25cc49e897508ae4e2c4b488f112e6191441089d5103226a440d893d082611a457384118a920d8c2088a0514411046478891b12e60a1445e938b2692094c88a81590821071645d8199038a4ea4a01941f091e122c219931927fd4ea610993a8a847064c9fa541fa806123c24584330ed24f3c29e81930bd20e5c6e35403842612e491390c50326091c29e842728054c6645d8199038a))) (q (ReplayFast.packedGroup 6 0x458a222c445037e4e2c8c48b1f244e3f2c3f483c70b812c7e9c58645089206fc2688043283a191426894711cd63c1c99546cb85ba06341098240888b06fc9c5844512b224cca1e8940888b4e2c22285930d96462477c46cb92762524a2e8451163d1116855938b0d96111477c9189125511162688445104246244ea93e8888b19e49c584450c891b2e10486cb12564e2c8c4860d0c891b2e9c586cb12ce24ec4a4943d88a23792365c4d1287a462432284490d963c14995543d85ba50f2a39c0590735498e32286472692498aa38c449130239aaa33c01f0715517649d8b79129151562558814a31b084c8c68044a87b06340f643d19d2a14144db83d10f471e8ca1e545192ca46462e89190a89f42cc4b2544386060c047b4543d932a10140be8508a633169c98c899193222dcaa1cc06700d20cb28fac00523e950a61e88542a84336ec350541f8f421012a08c8231a3e206c550818508b646a428683a90a31501e05880daa7fb198c26c84db132a26dc9b4c4b105ae1a1299dc3b30a31466641286f3103629b416b91990d094cce5368aa10b4e14641d789ba991b0cfc64687e89efb464c7be532d86ca152298cc3470b4e146292dcf29030614328dcc3d90725464633493690d5942ce8c38f02a15f0b4c19450ab837e1612781c7e51d1927de55094788aaf1c2c5368bc3263227da0dfc1bf0aae1e526ebc0b101bd155e0df86790aae24a25dac5d119651b2e7818dd68c1b2474228891e8aaf06fc338867926264e2c36585570c1928268579379295522ee14b82991181155e0df857b0cf2237c14b85571cbd1b2e0df86710cf21b2c2bd93328d9706fc33c91b8837f28240df892c86f3027421941bf8d9642ac0c88a09127a2ed44b789690b8a25cc1bc82e1042652ac4be8a0912e64e2c0df859311751b2e5048bb512de25a42e288f103fe42ac4968a09176a25bc4b9837926264e2c0df859314ee16d429885b70bfa1b2c9fa88011296027c54a8c5b11b142ae5048bb512de25cc4b4938b120e30b68349220976b28241bc85ab037e24b2504ca09125230b4504837926262ed410890ab053a064412294ab05d236ec53b84bf0a7a1444a45937f072a3494524919100e142ae504938b176a4cb46164fcba67610b26b7c54f10352ed65da946b14124e341bc938b1f961fcc41f93ef1ade13442c98a770b22130492d4fcba7162a5432286e325be35da6b7cd6f14122ed49c690b305ea4e2c9f784d1185a0de498986e30d3626f40c790ab0a7935be50491b8985b28244948a09262630b46b74ea3a72a17ea616d38b1f9620fc54a8ea327e630b26b7ca091add3a962308f9e9adf4e2ca418d6f1f9528261bc81bf14ee04341728f5f06f206fc53b82e5098204345da859328d251ac9c58ea512d624e433484030bf61ff45168a090d5d3a963348ea5107e2a549954ea59d4a53e298fc7f510813a962688a5c976b3a941bc85ab037e4e2c9c69411280e4ff42bd88df263e2ed2a08c3790b5606fc4945407a20e31b47e54ea586f216ac0df857b29810de6752837912514ff62248d35276b4b9c28880c915a94ebe05d8016a723084429e82450a2252ba996c557265a191a9b5cc4507ba2004635881ea40f28bc4fc4c2d921630b422e88c48c1b24743068645240e117448f8a05118d3e4637d8f909d4b0de47529332a69311247828e6aa15718cc85580c91a494cce495891d124a249ca3e8bd7144e2032995c6450c8e498e22b88f704f6242a365c0a50d9505460ad815101bd3a961bc892d24c60de42bd931327163a94494857b2656397c996c273264d4cae9b0931ea64f084469a85110a4e52bc31d531f903228b441089d5124a174440f86ad06c21344a078d349d4b24a49ec8ea31cbe3aa461682851d4930b6485845118594c4e29787e8a4c70de42bd94c1125946e647a938b0aae397c32282911d4946768b591cd0cc6259c48c85cb23a545ae35886ad29be172ca66437986f2084c0df85230c6942cea3589f89f0b26cc4b24e239ab2203245dc4032075153e385859086f306fc2918063037e153c9a285931f0a22ec2688e23268a4e2ca418647103228b4a61897506f2241a45dd3451f0a22ec711c96b12e2218471148bba716520c45d864712ea28bc85948bba68a3e14a03849509160e349c594830c8e206c38588bb28d616427c2d38b106220ac54a8a2d276a51ac35794992035153e0df85310a4615ec2d6854f0b753d7e10982cc8a9f04347af854f042650422a7c4d10b26018c9a2938b1f0a406c75c86470a9e206c4ba890714da266280dd4e712e53d7e0868f5f042650b42474ffba44e123a7c2d34527164d2498f932726253d7e2c98063021a4d149c584931ff61124995897312ea52b49b589068c33186449d49ad8a2215ec84982f5060a3d7c27489ac9ebf0c241828307000a36824d6ca2900b2273424a931f135a3e1448149ad9d723d7c47f89ad11e5359e3328c9099430e6c8ae4619895624ba0d4cd67037e06a418383090c324fc44e64619a14245b20d4c1990a7a45ac1098d67037e328486282390c3218541e582cf218a0e5408a81131a6a06a230cc1bf059e045408990a10352223ca3741a98af606a48b685e300ae07ec1cb8619203545b60038d73003628928b5c1990a7a359c2bd81950af606fc0f389771a1a42848498da185ea) (q (ReplayFast.packedGroup 6 0x2f4a4d6c1bf0cea26b2894c1bf0cea525c4d6c611035214444d693a900b141c633a830928120152647c6d9191d2fce2d785bb021a3fea5e9c1bf09ca161498981bf0cea2fcc2d586d917e22f4c4ef89bd097e13040f181e7081214f431085110bc6268c5fd839b20e12fce0df867517e6268a669c3bb09252fce0df9497125606fc2c28cd326c20bd492b932724c6017ca5c9361023a35dc322881b14da1a14168811d1aee191440c89a90cea122c5f9864b0c6a02c48c79128a4c7334c2c2857b26c2498c92b532799a606fc2c28d7726c2495c08e8645103629b424a8685264e017c168811d1aee191440c89a905ea19d45f98635042a44a49fc828104a2124c058864a97e718cc28885271b221ed45f98246a64f1614669857b24c706fc33a9489061e1044993829f08ce4dda92bd4b924c5334e9b0892b037e19d42c293132692489c24a8611023a495c93194710326334ca2d5263a4c629bca3b5349891e10cc0b59334a4af06fc33a858526260474a44830f2692191440d8a6d24ae520e24793350865495e24a922728ee1a140c982d124ad16160df94830b0a273636c8675245e26f42d9904a8b0b06fc27281bf0cea268c0df8585290625c44ae8675060e0c247b494bd139a4282a5ec495202d520e2c28928a4c3085c9304585837e1614a4b5261860a49849055479800e1eea305c305134516160df84e50b0a06fca3c860b0cea27344e98de9060e42842084585837e1b643059479092a161477c881b103226a45368aa1023a37a485b82f529062444140824ea9072f0c4a48a071275161630881990c1606fc36c94790972489c24a8585037e274c6f490b705ea520c502818d27ea109c8f25483823a520c323881b103229b44d494bd297f2f0c3328b5b11f952f648c94b39d362412987c05d00be178418786d297f74c3c0038bfaa9532a84491891d123e166c5bc54a586161b3aa4cc30d182151e60df9479292f19d427294751d12268ca48c5e308225226272867502de05aca40c64b092551e60df84e528f127de4fb881aa8f306fc36c94791df2206c53694909df3047477c5479a90206fc36c948910362a84a3c892aa91318440cc811d28e21912a40c1bf0db218440cc9263103629b4a409489292324aca45d4b905dd522633a848f08664cd40b589a2a90329b424a9458a4c7047493154758cea1394366545d8612514600380051029513e05e8016a87b12ec338869f0d360b846dd83c7077a522c219541d97ca225aa00c42f085a3e7c79353df88b6230a996cc6d158d4c2e14688fea4e30634a0051bb84223c146ba8eed09c6139c038516386721452855c18d00890af617a888a837f06fc15e8580a007045410d90029e0747ec91344b5896a46ea720c45b11ad09ee13d82509bcb169456cc4af1375185e79c89b8827b04ec09e824287a325141ba8948857b0af4720867112e6379425d8f0305a22b64308819907a2241ca568f6a87a339046f284bb0ce23c0c56c8611033210cc30b90ab07a208fc1bc9421014608eca45802703ae0e5c00c4ad9897619c456c4de5857a24f40df896112e64e2c457894a87a3390433882e107a237928a4c9d51ce93f2e5bb89069c830af40df938b127a25844ba8e8b1c8225ca781c69f0c221a826f2cca70c22408a1e8c2bd037e25844b48973117a17d49c58495097626f4260894b190a113440d882110462a8455289d51a3e2f047818907295a421c1e88f391bca1bf2781c67104260b340df8213022a16140c6930a87a3174c2a183dd07a137963c2932c9b3b124c0a1914899530d1449e4a358a3e28d43454c8da10e3c0a580c671097627fc56cc69b137e36fc09b927080732a8401c44459602206a15ed38b057a25943348ad908892c6e62585c1843618d2222c4450b8219c425d82bd037e122c57c8fe50c2224a433884bb091e10cc03b8b1b0d41170615e866912ca4e2c56c82bd125206fc8558445057a251c49c844b0b8225741a286690ce24e2c245876919520bd480d82172432367258dc2e322c517064a3893912ba4e2c2258b1b0b8224a258dc3450cd232a22e0c4bf247619c417a8c9d20350af60df844521564e2c2e084d1057a25644998b1b180d0af626882bd271a379425d93ef107e156c54a8c8d1f953796268941d1df10af62688671035a17d415e84bb204618440cc8ca70d4210b4168923b08920e843228819104620945168d1f0de63b146f288ff0cd21ac435685d52a053796216844927bd0af677c84d1103620645168de5057a421c4a142bd89a20af26f2cc07126917060df938b0b8250f46f28924a87b06fc222944f2716379449a8671139a50f4247848b15f204347f28611085a10cc6538dd2a7bf191415ec2bd103137962228671037e513c9c593df09163f9421684491bc9513e9c584bb1aee191441089d5289e25649928544a89f425ca274c078cd2301aa27c935287b22bc4a1519180d6019c2864445837e4e2c222919112ba51444b8541d903228b49f7532b825246f28c8d345088a06fc9c59191264a4cac4995191a7164d14a0e9191126a166c7205191a7164d148c8941d92764e94995c6ad1637115c58d4445837e11144ae944f12e1458ea1d880ea007025c8014b1f895e169c4dd47e9a35e20c2222c1bf271611142e0c9590b8224ca222d38b088a259c49d85c1a12e) (ReplayFast.packedGroup 6 0x2cd649581c3166a1974231955923fa247c9b084491132249449688c7123a061431e940b04224de48e5862f2412237c14a801d226a2ed43e6883f16e63de444b859f1ef9502e496892512120be4a058896a3fb556459a81c30cba118c32c86db23f955660e1865d270f118c9c35557832252aaaaac3c50a6d554e0c882ab03be076c10381aaa2fb230c469917d1181197e157865eaaa309d413f88c2aa9f0784312554d8e8e2022aa5c8f526c255268338b5aaa8f0abc32c51cba396123aaa2cfc70a19550e9de86d4a3fb19d40e1954123fa4de431982151b4a010401f81390b7e550c24551fd891e124c76b83bb099e47f42df8143048618cc10a95439f1a14daaa0c67500ba41dc36a816b281a123c2498ed7077616fc1cd953f8a2214da0e8c48f09260eec1cd8d9b03a154f61508658966b24ac491891f166a37bc8a5891ca397124c76b83bb23fa472c267553ba30623f29c2d385123d2cd659a952f8cea1b6c3688e89292227ba1e8c3d112812cd6492892b166a54ec48f84ab2a5d54ee15082ab125a242446f8b89188d54e614580892a6f2dfc7bb5471aa62241a59ac1c30cba11244958923123e12ac59a5379aa66090c122937928e154d60f38044aa6701dc09a80a8aa5f54bc47a5531a3062362a97c27312564d1ca85cccf28ed49c68c188f4966b459c48e4af1868a543234cc3c9078218920e1c1c315e219c434c8b350976193c21793b308591a660e192710af21a622dec9e103d616f2938c1c324e215fc34cd50b0d3154b649181bd11bd54ae2ca88fc9b37002489284928d332bc433881c31b3615f498994370caa193c2318c9926ee2be426089bd0d32079c29e86330a224e44a8f8e65924a24b446f89091cca275aa8fc0c921cd45363388c9926ee36ea6cdd51f229a2bc433881c324e215fca8e9437092a11242318d9b124d49c60e1914d15e219c4a1b846324e154a6483893d11e2286446c551f8386547c8a68af10ce23d9ca1b84490c9e2be424a8d9b9246549c6cd8924aa4f241c49e894b11b254961a284032a4702240c28ab49b37366c48f49c193823cfa6cdc91d068a35c43f28a390846366c47a5521866e006aa8fc1c32a3e15fc493551f83863d9c8a69271a4e2248aa86cc63083549c647a891f11be247450c88c6a29b4534a8681c305562bc4338951d286e12fc26089bd08c636ec938514daa1a08440e18af10ce250dc01b864f15f2312c25f84c1137a06348a6550d83862bc42c192e18ce21b7497089bd2489490e921869e95e32bc449253c58afa0a842918d34a53320043004af195e2542c0e1950d26262bc49e2905b29ce12543309298a78b2bc49e254ffa9fe4f94a178f1306ea4ca2a8ec48f09161da49f154ffa6b64f9478989bb29fe20cc4ad8e231265546e0fa81aaaa3325b42e58974941b2514475891511a624040448a0caa2f19d4a7351fb832618ec8fd853ca723015402c805717f5148e29385232721545609c8da4aa1719d4a8581c295d72bac2a155138542544610890e6aa1b24aca868af129b154360e18af10cea542ea1b864f23d1540e9bf8872a9ff4f941ba83d129fb452c49b51efa3de1a02a6cd4d9125951e60029478a9b3536449354e788be50da567c3450486020c5675437a9ce1102a18c18501c12bc6492892b286224b40e1857915e2248c9b0902f06c218f42cd85d1103e37043f2833f14da50dc82d4af1838615e45788959128624d48aa896695e324ac0e185791246247448f94fd068a2bc2a7ed431125953b600480cca9cf10fc3b49070a9af4edc48354998ba224f2a44d32512c150c60e186db292d47a633a86cd23d21b429bbc5b5097e1a6a99ec9df1ed1495e13b8902a3d345b460f5071891647a424949f38bfa26b64f987fc8387070c0d485868a63247c47a8c51118d070e0df867520e206a44d69313038641dca67925709160fb42f68bb103e606fc33a848b0ed2297432594491bda119c07480e7026e075c29886a0a4af06fc83889ad2626070c4de84bf0b6e063c29e916d24ad4c866d2941300820e6a693c1912861070e0d49071038626b20e8c5111a4d070e0df86752912070c52e848b266a192c0e88ded00f6152c09b82930d4218d43b48531289208740748248838706fc0e1858683a352640649320838719d436686970d2612fc4de9313031e14f499e863324ae503c0f6937703a2070c21d826ca99f12eca4154c5983e1b42a60c9451202314446954bd8b8a363299ec9bd0cea1b346f494890d264cf29dec05d27795266185929aa91352246f4411780ba00241cc8117092551c60f3945b826e01129fcc90d11e62dec462533b875e4cea99ed45b061d4c9e0c694aaa3db0fc41f6833d00b1354e03d8d5309260eec2475071a0e206a48f68c1f037e498e33a86e50da1495e33a85111b220e6c8f551eda0e206fc8b6c67507e247b2894c81b212729b46475071837e06a46d0c6e528e9323e5be892697a71b440fc9498935b06a42c0460582ca05bc07b4585a67a520a0d4c1bf09ca16140df81a9292e06fc3029093037e18144d641a9925216140df8bd30c0a13940d446058cea16ac64741a98b0a2f4c0df86750c1615ec894909320e206a42d686051a2a36843695071a12606fc288888f20e245b2849c1bf0cea18440d48511212641c4183916d800a45b2894c5852252))))) (q (q (q (ReplayFast.packedGroup 6 0x570615695bcab7f15f41559208ab7b084c86290cd0486064c04f804485fb084c33c914d05c256f434984c105fa25dca6355bd994e16d42db918cab7714f40cc8538ab7319a46724cd99756001c6b984fb1e863362adbcbb52b4e1714a35896eab6b0b446865531aa6225d2ad9c2d51dd54f0e9e19022ab631d7c69b55af89d656b618486d0ab5709d469b55a991c60a2469b890c9fc73f8c34455a78dae569664c93772475568e0c28dd6ab430604283525b8f9a566c26d84d9132a496c4dc559b907e20043e6959b0a15567e2ca85faab3b05f4285559b8d6a0c843005599842e303a963cfc703064b1aacbcc4b1f6956563a9956a838b19e434d81c50d39564e6f18544a8bb0c1ca2e49b18cc60be413a89b093eb125424585d1071a27d2ac8c16d02e60b3aac7c6790226123c72882cc839b073448c43d187a2252aac6c57d2071562e0c8958983be076c0f781aaa487490c5f855878fca39caac2c1f70d9d4a3e151928eab0707240ca465f8afe197aac0c62307870f0c30e557f9efe1a02abecc6316f555ee36d85e30d9d105620a8224aaf3171468d5577800a001c3fc557585162312ab9c2af1bb92ed62bc8bb4aae31b742bf9546843b002410e556f811612b420e5539811610729fdc2d52a711a4634893faa89b0e64a264e4f8b2a393a8d9c4592365148e2928522aacb086cab253a789ce4e9a588c06716213e861858fa0953b117454e556d82e6048292fc67324bd541e3349506a87719e4a1d54098cf25022863c36d218d51961b6946494b3047452c51038552440a92cc40f24b147ae33a91ea9f2f00cc7cb51c984324722ab5c28b170955a613c8b84824f3b140934f7d8cc63df2966c28b25993d6631f8f58a7f748ec9fd54c38d4a530a8cdc11d23355136184944ca03f047480f44b588aa12d2727c6691c9d2aa61458aa8a78b365c9e24e4d8cf239329c9d34527254d8e1849362a61b19cc9864a7d851e29f2ab3c6771b71429608e90a499cb18f4672551f8432547a291c50f0a4543c633990f093af0a244eb55658c6653c28eac66523a94d6608e9358a69704749a5534f823a4d3a4edc11d13b53e862f38fa0a077047481d4ca5823a329294ecd732539004e08e8012a4bf084c92f5215808648525cfc4ed173d2fd608e8bf4905b04744164c61823a31826afc11d1abd498633b92609dff11fc77f4a238cf2288a1aec04306b94ece21593b2a18f144c86353cd82e64f32a25c675289551962899464a7e704749f9400d88a6003252cc66b14b14966333925898a3113c62851eb89ca47aa8e9c63f23a538de08e8e369e9f04747a748af823a22ba718c6711c61322608e8c8899cf047467351bb853e46ea13dc11d04f5301e31e8c068c1719dc305518d8cf24632744c6751d11428633a90a090f719cc43d53f1a7e245ea7cbc1eb1f2d47de33891f69837047460d4dbd8ce636f2602c1a31809321608e8c8498b7047462d4649823a1922322c11d0c89191e08e8646aac712ec21653778ce24dda8dcc3a3237125de33c8976a5bf19c496f4ca78ce6329aab0c3a30725438e21590e2913f143c44f555d8d4a4d1a099c1610265471e10991c6806707ac019552780ce01a4197540b82fa141a9a8c5cd1329048e36c89df1ad644c42f18122a36b08041954b359e5246d20dbcb350ce206dc2319436a64325648e5c94313e7258c68d89348edb006400b826c836f06dc59a91cb2816132c9c686710386549c52e848b2a3a0e3432580b11bda01ec065813705261a8401b8d350b26096c1318265264219749dd844903f607f43b6946b124a249c4f98e868edb252c4b488d912de241c743876d18a106de0db9351166a1a4c4de84bf0386549c0c99562aa4f502c8e5892d28d6399648f8e4b9246524449341b79cca3d9ca939351166a1a4c4de940b038655740c7891f11ea249c46388df089e061404481ff123a392c0db55279cca3d9ca934e65966a26f49a88693097e502c8e581c31cca5584ab2892d124a23d44848f1b13ad55960c795638a7214fc2888356aac330dcaafc2af1f8139968e59351166a1a4c4de81c32a4e55740c78e64aabb557429c5527966a125433894372396502c4919527124d4d468e5940b166a070c9a88659054a2be433884bf098226f4aaf8c36a6a34d4457c8b34a6a32cd433881c3097e13044de93512abf326453b81e71616557629f95598a222cfa9a8d40b2396070c9a89547186d4d4659a84bf2816472c33881c32ab2302c6dd869d0b264d444918927125a51ac63f891ca6a34d444a55559892a5562aadc95b1202234c49b8a1911d554a6a948960aab3472ca0581c3124e248c32b95278892549ca35891f2923346c48e540b966a1b740e193c315f12ed636e8671193216ac5da869b0a2226f40f381e312f24be431253c38ce212fc26089bd137e1a749c3c1e3270b18947248408a3972cd436b91e90c122cd25dac67126ee16ac5854b35966a472c3299387166a472c32986db088202c45da82a104e624949b6892d12120be46978896a39724ac9e18bb5166a0a848e5940a976b2cd45da892b270a194c9c3c6e10cea50da9c2c1c30cae118c9c24bb5966a4e1c3298bb4a70f070c9c38656a3fb0614a0e51cb8cea1b343688e8929212ed636d892b088202c45da8f6727092ed6737936d125a23d4a5c8db51211) (ReplayFast.packedGroup 6 0x138c27384391756566271fcd9106720162206c2a518a6391c33c8447019635cc107833b00b1083e24583f5097e1032056c0ab0cf202b41078e3f09a2139c066844306c24db475186918d22252a9bdcaa52ad53a8ea358a7d107e31ac2a193209c7f1104afc854b019a124c52e805d1a1d083e05584cb1d46083c71f53179b322512414c1bd11d1083e9d3830109c6391c10b86790b06364432b865d0886310c13088290d420b8c10781faa0c7256c49988e7183a338667090ba9c7f38fc7234ea39c8e0a9462993a71c7f10fc19c8ad498a7085c1808c5298db40ac40f425792b218f440f8c6d1b5902b605580ad128625044a2894b0e961654af4890d05f250d44208d591d4502b605580ad2bda095a63ac96311d216546144a9f84ea09f446d42fd922a06f446e4257a6da57542c186910cba51ac13982bb04ae134453e883f18d615144f9425785f21104058825528d631d2056c0ab0cf257a49b68691015a084c170939d0c6a4c5c56a8a9f013e063405891f709a229f441f875f05760be412b40ad81561a44af4936d099602b428a8339153e10fc05884d114fa20fc3af82bb05f20bf2621c67909021a5634b82cc85fb062447f890111ee55e447e42bb9222244c48a95791215080ea958900831309d412840ad855e3f04af490890cf2492c56a818909a2139c9bd82030b262d3c34982fd015a418c1c680f90922074c0e382c303f5080e15782c1098226f424080ad030e21ec10182bb039e03e2348c96912c225bcabc893c85fb51ac53e883d0e1619a42c8418995aa19e421f84412bea0cdc1b480c11ae612fc4de86910d26124c10182c3188502ae33c82fd015618cc288960115aa423434a8115128623e44a5874b031218f433484d109c6139c3569451107e21143af86f31c7e2ac4ad44e3f8cf204540c484e311f2232c2be95b70cae243471f82f922ba394c1cd82d10b6a1a82b00c0ab0a2218cc17e844908c647f4ae984bf247625daae9c11522f6457427184390736020402080aeab8f063c29f55b7822a0a9406485eb01020c0418180af09824fc28fec00b100a371c02c805700aa1f143fc8411030a100c2688bbd8a1629a655d8c068d2b02ac288863305fa19e456a81150312134427184e7000a1a54558936d211a4b9c0588a69120e246c478893d11b209d4225801d01122ef2534ca7d107e1c9c3af8a6905f2399c128508d8a22397656a80bd25cd2ac608a86792bda032418080810592050405746958cf202ac2888ad5022a062427184d10c660bf42be8e190cae09cc15282af1c7e457455886949c7f1a5c4bb4695a6da045433c86a105a20b94057808101621a54483891b11b21a2c55ccab918a11a5653e8695107d380e17c91fc94d323cc62888c48d2b29a434a4a7daba6301ca664a698ebe30ea34ac8f3122623146038a691709062621f84411aa60fa424940ab85fa391c9b680ab128623e44a5874b121a0be413a8e3e8157492c10d8e4705fa19e434a8e0308c602ac72e84e7031256dc53e8a770982423253ec4d126da0b0424a89bd090229f443d55b78436471c7a187b7100a275c6e34e5daa3a12fc3488c990c9e3bcc7c6835709260cc49f14e038d2a391c9b6924b04360bf433c8e0309a256dc24a89bd090221ec72e8a7d85ea571c48388f1127a29f446c55c7aba620fc421875318d6347cae396012bff32044d98934ab8f23cc4628f1b1709397634a867905fa391c925821b1c06134472e95b7a496086c56a8e4726da0bf433c82c10b2629dc0868491066e110c05895c712d225bc48d88f12b6e2eeaae3d46b2b8e57fcb00c9631202275c47555ffa3a60be441f88410ebe35641288c2904ea236aae3c9152b8e237272ec6950052492c10d867905fa391c70184d1092a12fc2608691090202b482a82cb25de03c417a827301624db472e95d312d225bc48d88f1127a56dc12890bb1ab21d8272ec83f10861d7c68f8251122a320448542c18cf20b0435083972475380e56a843f088257e4198833701823bcc2458493097e13043488e03030e326432892ee8d2b492c10d8e4705fa19e42be869508c602ac72e95fd2a3a139c0c495ff14ee4236172908cabff14dc3508351247557f626089bd14ee57ee0c785389cbb009c2be821b0e82471c7a18019100a015c3e2818f05f24a2455489bd0ca60b4472e46958afa492c10d8e470cf2386432b8ad5055e02acafc84e70312033422183310a6e29dc34a8693211957e621f8441066e57de2a58492abeb10fc3b4848aabe707cc0ee55f1843603241808303175609b2af7c1eb05e53d9e2318f671dda0c049d355ed842e030c15390e6abd701c413655e988c63d9c061806309c6364422155e786a214daaf2cc770d5d578e08684ceabc3064498b4be385f2198c7148af7132a4ff44db883703060b5c5f151b585f2198c5478e2915ee4ff44ca804d106e26dc3a686f303060b5c8da55af8cf256baae8c975274a5742aefc6db0e2557762cd90ea9aaf256c4ac8d5712bd576e11f82ccabb325044a2894b1c9e238aaebd46b1b5957569aa8960aba751ac35a55d192ce25d44778c47123113de0cb81e712ed0f461e889428913144427b800b10221edc2448dc6ab9f010401f85beab9b55340d755cb807e064c43355c9848654cc7af55c783fe37f2ae2c5c51775570e48c944516e5)) (q (ReplayFast.packedGroup 6 0x1469a283f50cf201444e088f72bf212ac8b388fd0a221f4c5588115019252024e0d5f90956460c5ad88d1106218f49cb85d118d614442a189c106c2503a028d3450cf24efc48288ef12764e9473688d72bf20a2400e8511296620443918115145a014467749b187ea57b4a7f83f50156380caf691fd26da4d1425589b109a2574c41f883d18d629b482c8e8d11fd26c61fa80ab1c0657b48fe84ab26da118c9a286792a3a10fc2208ed706c21da405e8493021a01141e483c51c7e58044d884151056480c47f4e3f8af20a4c29b4e038dba07148118bb5898226fa558c4e709c6085c7c58ab10fa5270627384e3042e3ab455887c4936312ac488890b0fd256e2456c94912be24ec1a293148997132c60343f5915a02ac2bf8bb526fa02ac2bf8bb5115a19e41fa936d1362084c155955f0c6a4d1458d87ab031a463428a804106760ce4054824305a227049b784d11bfe20ac51695d29bff1a147078d5d8b364ca24e0c96711ae24640c2827f138126c61fa88ad015615fc5da86792abe26c2646ca6d1eb1105616a82f904ea3d645368aa519d6105434249b19aba26c4465890d129223e4ab582d51c05270617c941c93634db4afc9345015606b42fa89b1092a54742e884d11bfe1ab24d8d34526da27044d8883d14da58024e0c8d7120a257c48c893b274a022417c89c10d5d26c662589b12632460c44891b511e526c64618889118a41647e689b0989754ec4674bb58dba4f0a4fad02d103d192e4fa82a5042e19e4acc84470c9609ac249830300e2045494349f5854a314c75193a687eb22b40558d9d176a0a9462982170afe018c32e8c4b268a38fc7518447019610444fa9171031a463400b8041072a101ca1d80a907ea125412185c305a232344a18959126a45a44b34cb3a1322f0a646cc8d128242cc4a44c8d8c7a32346598684991b257c646893a93eb02ac6ce8bb51aba02ac2bf82a50cba27d4751c2a518a63a8a4fac063015615fc152865d115a312c71f84491b3a2ed433c844701623d9c4a0874b119624bc4a488f90b36155c0c2828b05aa27d47f1872501be0dfca754f67a68a3d9c255939719ae460c8b388fcac0326ec82c95ff8b3623f266bc4ab19ae23daaf4c83116b54e5e4649167119d3d9e46b8905272e31426cec6dd22352ed615282171ecd22b6055857f176a3674aaf88ad129625d4a3880272aa5574e60394cd0d6152ce46b8905030a4fee04480e09bff210c68f883d14da20fcae982f927f637fcaf48506a7f7232c4a488f905aa03426ffc75f296522b6055857f2abe2ed46ce936d004e554c6ff88ad1286533446888ff27f6259aafcd5f9125e113c46455f98896116446555f1887e11043b495f69bff02ac5da8d9d0afe557c01395531bfe20fc63595f0a96712aca5955f1a6da2e3aaf4c1851186416446b55d392322434843c8c5230623ca6ffcc0709a202ac5da86792a3a394444b82f5281237fc84384470c96006c2498331021a570e2dd8536ab7324649f8cb5b11e5367633c8217054a018c62985110eda045406485eb01020c0caf893f109c63672acacb8511e94f4e9e9948f0d6955ae465827f121954ae2be82ab2b1502ae05593e5836e1344496919daa0e24928bec18911f110362068a0ea0a321046ac8d0f923a42ec46f440d80e229fa056cbab251102ae33c80ab268a02b4224846327ca1034687936d20a245f4109863509124ea4268919d107e21044218c6b1ab2347c9f293e9268a3a14749952b030a250c9ca8bbcaa574db49a28e8527d212acaff53a98cf24ea28bed17d29ff250c471890d13ae23e297fc2f92bc945f6a3591fd2782460c8be51fd920a259c47791cb93ae2462828c0ab015a1034687936d27ca118c22493450dc2377415591cb09a2467441e8a6d20a24bfc4a45051a7ca4db48ce883d14da570c4218d1f1d8a20fc3af934520a24bfc74a82f90952532c30c890511ae0624adc80b31371472e05586e1015a10346ee82ab1a1e118c22486792a3a3b5c72889770cf254742be90870c96124c086804507920f1429b851123f9421e2a5952aa0a34db49f29345233a20f44218a6d1a3e4bfc2828e7b12d9343e10b80ad08c6112405586e100c614448fe81150192020457590e70542574c0a180ae95d70a946ee40ad815602b420645278926343c24744cbab2a20fa056c0ad26da02ac9a286e10cf2195c32d827327ca132c2688a7d107e20f4420884518d629b46ac86f327d24c0c17c92ff04262c1431a8e930a22149c973818526fe414419444cb8cae4c4c33c843f088257d43b48ed70926043408a854b008a0a4c58283c910b902b605580ad081b0f449c98d5729fe51ac4f940ada76a018a055c67901562c6c0568691081a0aeca3593210c7a472c2688a7d107e31acab5440d815619e458d80ad0d2251ac99084630892132c206931715d61344a834aeb9c8e51ac990863d0cf22c6c5759087016238fc2235087a8d657a449b88d311d6061414a801d01be421c39255e98b2a384c2ca957918522382575c95b11ce233c499801d030a0a5420190bb15d620041b087272b6f375c223556ba8d636328e5c6791636547425f91cb24760d84ab551cb857651ac12b91cb05f231b215dc2bb1219095ea35891105f2095aab5c46327c6111ca95c0cd02de0b2a206ce47054a314c71f840d1d47) (q (ReplayFast.packedGroup 6 0x19e40db82c310a2144c02c811522f6124c1dd8ae7099f133c0a2897695cf0b0c33c8851036e144c573805890a30d7c161867900be01743768316858719e41618e4d10a20454669ccd31a293bbe77788f0a0af19e459c958e858706dc1af95310586044c08a807120ad0b0e0db867916720d7cb0395310586124c24783bb1ca20e6ca3483372c0655d2b03c2c306be06dcb0295b9022619e40db8b392b1e124c19b9564ac0b54bc03889f10ac90b0e0db82c30a1e214425f8d152a750b0e1af82c3036d54c60fc85eea63f19a498f54e5a9ca0bf298fc591263e36b2161d5ef2a6219e492586ed0586124ca7883372aea07e4b01c1f50ad557be10d924aaa6319e4ac9924b0586124c19b95b886bf06dc1af85732812580458a8e03281206dc2b986792b265484a9883371446124c2ef810d0aca133c0f783c90782187aac9c0190036159aa90c6790916123c08995212a5d54c670181b70ae619e42b385631762044c59c8e5105954dbe1b589969c9b06dc287953a90a306dc287959286bf06dc1af94092c024dbc33c8cf72c0653c44ce833d0776214269fc007002d0d7e0db960326de19e425f923b1c9a0dbc2238d3f2c020d7a726c4bf1c9a3454b004e4d897e19e401b8d152aca57bc4ce8e4d2a61580e33c917b091e57bcb00c513002d57be376899d27c50d7e0db805f00ba19e425f835f0c6a086cab291ed06d64eec10755eb80be01749dd848aabb7240447c88f71f1e346aae8c94b127a241c46c800d12c156e62b3856303ee17baad3c577033e159a95ed2bd10f1564e0db917b2a7554c64de9531067955d62f79336aab754a42e3955aaa830a9472a553b8a26201400588150f764dcc3fc5531890a21eaa97c5671762158a9b7c679036e143c2b780630c6a086c00b899d0ace158c9b791dd033e0fb42f7551d87da0fa42b154ff8aca0fc42b354b3aaa255d2a4cc493022a0b0c98a8634a9030b54a75546fa93224d2a24c2a518a5341e68388d6a7cb0b7416653c392ea257c4b68e4f11dd4ea64bb8056a72f144402b53158a220162984d5cf2bdd4a1e17c85cb2bc948060d59288a3fb2dc40ef51b5aa660b328b7c83f112d45a617c8ea69707198c5c151678416078c163515583d2066a751c5830cad359e18082ce9aaf2c6429b83bd00892bfe3318afe9a0f23444698375119d2d4e2d08b5298ab51ac3574c33a24e0ca258cc53b03d214da584d46b1611295e48d81cd1225283613a822a915b064c123464b855e3862244c30319dd06de02884e52a5e014427281b70cea12243258b1b115a084c31a8d07002d2706a998246915b014427281b70c9627043e98c330cea54742448b1b1ace3a8c15d8d5726b612544568c552782112423180cd144a0d845068b1912852836506915514ae238a8aad183272d359e244805109ca06dc619864b0cea2c6c3e9916908c6193c066947507e2289262acd6709ca5124220836106d202c477a82f518a9359e31386411286258c7b8896698ab455462a88ff1ace259a8aac9491ace23e262acc552782452c49b82752401315662a896c9d47017c272955f019a4aec00b4c3380a213940db89c10fa619d4325951d091210441838de926b60aec6ab85c32642215c32084cf07764dbc1b085430fca155c61947d3a0ee274a325c05109ca06dc4e08675042e42dc376864b0fa6563c75183ed091639446864ea389ca19d418286d1216e2ec46c88b8d0ca65122325c05109ca06dc85b85c313820c14a048489054a192c62980cb1ae64d6c99090a1092a355c28d95931392189c4198681186730cc4a44d579aae25024e0c67509ca1b5c64386d12b5e0c1460f89f107da4dba244c05109ca06dc8aa916700a213940db95a70cea547476b8e3f1d4612244e08e5112ed45a633a84e5289257c42208369289d459e02884e5036e455433a95a70afa557caf880272a82459c02f81ab2512194ca3a83ed07e24dba8b3c67509ca10441838de90da22ec40f9916ea2ab19d427283050dda5024a0785110035421eabb945123ea3ab47c58a1928f1371e40295071b8d40aea8389429f9b00e43f24f67915226e2751c6790c6a084c0ca85392626217271fc3c90b7d005e00d8017088d30ce4af8c3312d9311e06182a72bd63bb2558c31528dd014602893e494d715fcaaf48498c6609c21fac4ab2c0102ae1688a6a80a30fd433c80ab1c06014410986350fa62124558894b11e224f44ba88d926fa12ac73395f9030a00744e084d122712ac60558e03268a21241fa80510fa64db433c82130c6a26c46238ab10cf21f4c10986351a0e14526ffc6250c3607cc1054d0786760ce49b74c4793622704558c4d12ba620fc4218c6b1a3e2ac47468942956357e42558507030a3a3446849c18a224ea498449b192ce4e9448c8d8d05f240aa424c3f500a21f4c0558e0308c60ab432e85792ba24df47ad935522aa24d4a4c88e1188e242a3e9c679042618d4af682a12a3e324c3b6851116be54ccaed40518156380c1fa805112ea252c48384ab0fa657b4a9847d392ea0b54683891a80a302ac70183f5136201448fe94ff07ea4db484382f90fa623fca6b8b9d1b591f4e8c188d113ae2302028c9b10156380c9a283f50cf2018c02889431196238c4a488f9052a061416a941d05ea21243e9811519dd21264a482d5109237fa3e9c5111029) (ReplayFast.packedGroup 6 0x15a40d282090c3e07ac4bb55758a260b0a12cc67505fa092c85b8305042e179412c8cd8aab7086cac9554392ba166c4b8553b833e493a274c4e90cea1394500902f06de0db4a9d8deda0e20e6c29380411bd954ee27484e5205e0db41b7845f19a62b52718c651033238c42dc5531833e15a2a94c18306514f9610993e4aa2f061446754e78cea1b540b58527092651d619b8e68a66f016c33a86d502d6149c2498513066e4cda9b1c5e52a8549fe36d8ecca447176c4f75147861648fa2fec5fd1a3a505a801c1a125113bd676f93bb28e513a6272902f08be13a433a94e7060a1bb419c8ef49a83085c77f4b8186161b52377c2891181155e201949c89d313a436d86d70cea155c272845f205e0d844b689670b8a2464320893b2be2100c65e8c6b100217ec85d935b0c9623ba2abd27f09ca280427486d70db640bc1b0845f0cea57c4afa87691302400c24a85570c960a4c56a835326c634246f4808301c6170c3778b81122623fc2cb922297032e0416a8f1b044a08ac3aa86271a812e06479914728811bbe48a8b811201155e817845f2a2e3424041935b0dde155c48988ff17031994506c2d51419155ea3a855705aa1a2413a8b808aaf23f46ad88f70aae1ffc4065475921623cc20182d528e9545e198946c8ddf1bbc480549d92c62694474522384ea0b5432e9313293904ee0c3813b244552762168431092a020c5c086888ddf0b5448a895b04ea1994a7586ef21b9525e0028007001551d633285c51b3d49fe27295169e0702b45d895f298074ef4187807118052606232912b01460ab47818465055a26040cc865c9d1327b421844e98cea3a2402e805f09d21b4436689f12609418e23290889e270aac36547e38fc642ea744ce891e2617b4a3a4f13a92e375275ec75103313a26a3a867503f25272738ce312ac538f625d943d0d3e38c473884329c0719d42748abe9bc7378c6c64ca1880638523e2c5730f89310e3a08ef3032a010c1ab4ae783420a945fc8c968ff3547419b952e8f8f49fc4394019815e0064ad786d709d7044c18484eb0cf20b3c1098ae70595006605781b7003215cc36d95091d121f162ed9228803302bc2728018899f100c2ca90792062269200cc4cf0f8a006209ec13d030d1f160db856f099e580426781b70cf202bc17e87c5000e08b4a2894792aee002c2e18d1a8f8b02bc33c81b70bca01649b78c8719ed133e0db8679015e0bf408a917b000a124c2f28395190e133a17ec307238500660578679036e0bf4289850f0016006c00c881500ae0164a3c85690b86346c3fc42fdab260b0cb0291c3000d0b0e2f2836b0ac502be33c81b705860b0428980af022605cc97440af85fa02bc70181b7058218cc16184e3188e1f1400283011d791f1628992770032205402b88110f8a283c8c18f8a85fb02bc70181b70ae60b0428986330586134433c82fd022a2dfc02f85df059a1f1c621856900e25022621c43d086e020411d865c8f8f21447288ca085fb143c289918b100a20543dd881109565772057c1b70582143c16180af0aa654ec17e84e31c7a47221afd37311910bf60db80af0582143ca9d81150aee18cc33c82cd05a20bf4313835f05c24e4c789863f121a1f1c48a435faaea580c78d890685fb0b440db82c10a1e54ec2a885770586134433c835f05c248ec1718c432a62457417a89e72bb2193c22180b1017a54a4aec955b20c60bf435a883f2bb6581e3af8188aa6306dc160850f281254ea831ce3920c5310e4de8e5096ff0c5c167435fa68a4d6c1af48bf93ce4572057c1b70582143c28986330586134433c953107de006c08a843d086e0b3404086570cba0b44041823b02821b846218273015e457462382af071a502417a8b7f12de241c47889610b2a22fa5bfd6030cd2530c41f960716fe3e3ab03c669298620fc41e870b0b222dfc1015603aaea252c483893d18d22582a98c1b70582144c16184e32c0601c4a988568ac07581cb019228ac0f4c04b01d40900ad4ba69748054999b198c66686aca7ab100c8f74bb985f22462160c1b705860b042738bb8a2f32dbc4824bb98ae6121cb028bb92812564a5dcc57310f7121c004960a890f0fbc1f98562858306dc9ea95ef22f20b0c33c86ed0582016c02a85ef2c0e4cdc19b8fa7097e48ec84742c1836e19e416195ef2c1653c44ce90c7058221ec16589bd2c0648ea160c1b72bde120424382c1067a0f1c5dc5603872e1242abac63f29ca24429eac1b72c0e15bc161934526b616e49c981991e26139c0db85770ade19e48bc82c327aa55d421b836d28a555d60db867922f20b0c26896032812015c19e848705960b3c16882170d0620acaba8a2d0c7e5394a795603aa62580a1afc35f2aea1a0ab05c99d2a5d582634285a126e9581e8bc81b72b72581c02d960528122672b03c1b722f20b0c27393d4ab1f07cc0f78564aaeb20c4415855b145a530c4a5896f12c241e449e517989c60b0a82bc95b11a6003449b435f92ea0d7c48c4f9d9f3a23e2726c5c7126d38e67a0896086bf0be49e142c38cf206dc1618e0306be580468ac11522f6334c2498395099d334e33c811519a645ea573ce51091d21460208e3886bf06dc16185730cf20d7c2ee951d0ac6124c1b5917886bf0b0c701835f036e15ccb02816f022619e482b84930436015419b8a548587)))) (q (q (ReplayFast.packedGroup 6 0x2ed617282e323ee015a57cc1f10c3a2ed457c552184260b8480b54cf8bc61b6436954c58012144c2b583371dbd52fe00c871aa96b15bc287952ea92b3e2c52491f4a33700142fa919aa907336438d4bed97da088a54bc28d152d3d564a38941129219947aa544b915e2472818d03117b1133e48e8923099e237a7eccfd906594fde00b891ea7ab0b4434553bba72a25122dec69f0b7a1a6a9cbd23b0d414e4609d80f0a697037c44447638ec6124a9a4c67506121b5295ec1851fc52e8e5d188c6a42700cc90952ada73225ec481529186164b2a8fdc96d1d0e259a3b1c3e90ec5436e83b816b0da9405e33a89e2949b29343234f8d8a22143c9cb83251022002c4cf8bd69307143c66e479993061e64ab04dd38a86259a6dec9b312b135bea108dbb24250ea61d783a90a09307e289805694df50c446247d39de2187a274d22103a329bc8ea401789d2307c49484e9183e35bc4b881d109ca19d43e981a91b7a125491384b9002e405c4ae4dbd83a219d4245848f22f657d43b4811308c2111c2a59291216d35be27281d10cea12ec52e848b0ed257d422384610a9605a403d8d6f1f1a533a6b7c6750976122c52e90b7060a222ca4a8f9f2195307e33a81d109ca36f4a1b8d6f0892070c60f84bb09d2436c49596151ba547a61b0837b2b6d436e37291e89b7b307c33a82130c6a35bc25c90c50976489c27281d109d21f4c0d48dbd002e454450295f1084e4fd4121818d056d307e6b784bb092a13940e88675183e50dc9b0844912565854a3b4c1f89d235bc25d84b9244e125427281d10cea1f4c0d48dbd183e25ec00b94bf1b3720c45f9ca950c8d005e5f98d9b002e14441a98b18983f13946b781d109761f4c6de893b120a115c1468c1e9b7b0c146de4c1f8c9220644d4882113aa2464482811d183e0bd474d4c1f83a2259c5c5cb8b1bd11f4e27486750dca559c3e986d1060a307c4f8944b07da111c23095f6a0bf08240c681de9ba712ec9b084b9244e12f424a82ef0d0a572c0c9851105a232bc9c84c2387ee308a6cdc11519a6366c24983e10c3e078c4bb4dbd8cea092c10b90b7059e178c2f0811319b135be27281d10cea122c24787691ade111c03d8169214235ca6d0ca77008a1a840f385389adf074433a84e509161da42478d6f0bc657d422384611bd20c2c2a54d6f80be13940e884e90cea35bc37294c50d9935be02f867509ca122c6e1805b091e432cab19483026a01dc183888b1ba52fee4b18e3712b12fae4e58bd6935b0aa4904458586164a3a2aac69b0d3e50f42de44859b7a1a7a12cc6651059074627282590a1e07442ed856d1bd22c54b13960483a3096428784e50cea16142f285e717d62fec91384bb03a258a458c9071084a11020e8c2590b0a17942f38beb0cea13945fd84bb26c213a491385c30a1e14bc2aa91eb088e10fc1c684850eee112421381d1032647ec29e82730b2635bc326893912d6100c2c889ad0bf52fee28786350916123ca4a807f29062674a5a4beb8cea143c31a84e50436005c9dd84bb2c15161612c84e50b0a2fac25d962097d737a433a850f0c6a1394247961d02d601fc850929c8b0b1394274956709764eea12cc4e50b0a176c6f4825900b6589c2ba90da84b3139412c85850bb637a433a8bfb27ee12e491384952c2613a477a929d00e210246d0905f061607c428996010c3e149c6f6807703d207ac2208d09195e528c2248bea9deb139433a805f06de4d8c9568ef4a0bf12e46d085130aa20e6c8f54da19bd201c425e84e50cea15ac1b685271b4a18d25fdc58504b2176c6f484e50cea122c7f293489447394c46342598b0a176c6f482f509d2584c272867505fa09644e9929d06de111c21f80b108c236142a5848f1ff61254aec93e50aea576c9a5811d1036206453689a92c1a583c4828189123122ae4af8905115623ba2c2ca231b4212ec9b084e926b616142f384e50cea179425e84b917f612542e193d502230db429381110035368651184e50cea122c2478fe52906417c0b4899d14a91616511858509ca19d46f496271b420dbcaba843f28da11249a494cf092a58426d0c4e52c4e13a433a929d2c3212ecb0e4a238b0a1394274867505fa288c6d085e519a65804a9084bb2c0617949b789fb25793686272867505fa13a44e99567245212ecaee458589ca13a42c2849509764d6cb0b93611b42170c2aa93d5a3d610fc1c6844927a9368625d84e91b41585e2748585097619d427296192ace17942aa84472c0635ca2c2c4e50cea122c2478fe52776585c2aa94b50b09585e2729616a77719d4272848f09160bf48bd81132776005ab14c50f2a3a370c29b95cf1aad518e929864897d724a4a318eb917d5589e02e94e6ac2313a449496112c35589654a8644ac47144c02a53d59ade191449c896b27aa25c2b10c67509d236e2b0fc96d185223ba297c52f03315876245805f00b6370ca4150db8cea01740b5830d0a4e124c289833721b5586e4b68e3712bd58662f38db8ac2f19d49a486d4ac2b29bc32256138db22c02b08d1290c892dae2ca8b6b0c89583e5e19374ac1b33c448c822112094dbe289936f000d582e27480072c071b94ad755f39c6e002aaadc50f06a6556c31a4a238cea0bf4a368fe52aea288aaeed17b2141576e4ae89712a8635fc5e155d980b2045424983e107d2) (q (ReplayFast.packedGroup 6 0xaec6dc8b2703862a0c8f545af8b5e187a0e1c4e522da2c6c0e1805d0266005c33a83e906d20f8c76f848b092641c4a098ed7167e042c2dd861f0a7e082c0e481b904d92c9e20384e502220aec58d8b27144a030c80b4b278cea2c6c02e83e91c052c6e02e836f1dea0e548f5427b84f6246215dc40709ca0aec088440789ca101c07281110cea083c6f486d1139b1784372420f89ca19d4a4c8399041d1f66287856d0ac5101e2728b27087e11244e680e50222005c20385c30bc239ec3ec440789ca2c9c08889cd0cea2c6c0728de92ace1b3400b867500b242841cc944d0926101caf14b2781ca04441b4820e939b19d400b80e509ca33dc088805d02664dbc107c4e5002e19d468a805881cb139408880e5041e265c02e8133139a2c9c541d2c327b52736272811101ca083c4cb89cd023a005c1b08ef910422a0c49249cd80ba0dbc77a8395164d265e33a90b7042e0fb4959420f8222139410782bba2da4ef46f4420f89ca04440728de7087e112451281330cea1a544ef82bb01ce03a405e931500b22ce41cc899712f6083c29786490b86480441089d5238227346c68914a38325ec324882113aa356408e8545206724d485d88e89bcf19d41f883e9293237a234ac36f25b1039600b811109ca017433a869501ca379c70183e9144a4f7421f4e03ab2e3b7a6f3c4e501ca044433a8305216e1b441f6848b0d2e3432072c11109ca017409980e522da0c3c6f440e58d2a139407282bb802e19d423395f081cb139408889df0d2a005c6bb82bb0c8a208440c8b1713aa26a43ec8e0305ea379c512843f016203a4072827b23820b8410982429bcf13944ef811d06c215246f34e03822213944ef8695002e35dc322882113aa04746f485c30a8a4c823ecc943128a17143ec4695822204cc33a902906de179451286952586099c819469589ca04441b78a251c0619d402e813326c6300c066854b168a1a548bd517da2fa2432601c36f144a017405e8c02a02f005c33a8467286d379e4b18de712b12fee5fd8926822313940998d3f002e531427281331a7e54846f4811109d6405c2e18361124a352608e8d488223139400b81331a7e531427281331a7e19d40884e7ba6b639ec4b694fd12b539ee9ad8645103620845368d590bf642d473d55218cea05bc0b587631449531652a9451887e03042334d3f800a34fa275c13309ca005c66994c528a213ac69f540589ca04cc66994c50cea5012a62c3091a7d514627281331bd244c42f69451022619d45c086d0a8a335cc4fd8a24a8774d6cb0a8680a337001c8cd5409802e04cc2758f68a80b1b5436885db0dc94fde04a8d26a5930c3496480050ed94d260c8853ea67b047488a5335a16e0c1489885eca56718d49598492a5fb56bc99e52b3822a4c5294cc19105520902931c5ed26923da24e6c9cd12c5493e0d0924ea42f206c32251e7850224228e0c8f725fa0d1447e4e6d903226a474d4ded800a06a26a9c3411371300e02c80170cea57aca02936e9703123c34b82ca901f24e41a2895c8fb3251c9ca8b6b128106a6a2880072aee4acca3c41338266139400b81b70cea016c2f38019238607d4a6286cd190e27bc185805f1bda149c5128441266a0d8432784630ca6581401386330a1e300c4398e6d124e522c418879117f504ce09981a90cea13943ec830712511f6636886d50bc61b920d4c133125204cc27281a912d6005c4a3805b00be19d41838cd32a421b544818bb1101e085c13880b10186018c46a921718a225743ec8724901f005c099894709ca54844818675060e1b540f982fd12ca017c66981a912d6245c9cc8b810eaa1f3c79c8d53101e50ec02182e30b6e07b449c9397031e100c24a88ed253205f4225850c9aa719d417e8017128e25ac4b2895d171755e449c4b8189ca19d417e8a29026625944ea95b695674fcc4864133a02e19145c58d53002e19d427281330bc62e046f482f51566405c48f81c303e2208c68f88191352206c5369361023a226449594b91212464c34082810b26167c30f870307ee1c7c286817d030a02d412a4ab3802e2e2c6a981330bc637a40fa8ab3234b143c8d24d5389ca06a40994bfb923e248c69c891c835336540d44133a02e1914272867517162fec5c085c30266047441089d50a8a24925fdcb8b124e2e2c80b813327ee2fec72d91e697f72e2c09984e51aa60474492890905022fea6a9c82113aa19d417a86d50b86070c08e805b00be19d44928909197a427c1b088df144a10fc6a980cd01ce03a47815017802e35da5fdc821103227544d48cbd04a20d848e041339716016c02f84e5002e19d48e185e7061607d4a628ded0a4e2894220933508ce04cc4938bfb123d04ce287924f0c6a478409980ee97f7321440d8aa1176b247483c892297170c1c5c585e31bd12e2e5c5830709ca498a5c5c30709ca2e2c10b901728122ed25c5cbfb2aea5484183811d12f61134324882113aa2e2aadbc30717152feeaba84e52a4219d417e81a9060e4c2c6f4844d0c92170c0f988211ab2017c669896317f6015c49a84030bf6164ca1d90bb05c607b40c788e8a87726f4a1d4bfb889a2feaabac01709ca548433a82fd035204744a188f9185a2512a67c867031e011257cc2d5044106a62f181a90db22be4a67529983fe1714a5e8c6b1f8e4a628fbcfaf1371) (ReplayFast.packedGroup 6 0x19cc49652b3966202144db52a9893a5682941ce2112aa125c4a452818d864afa932c8fd129a498e20792b6a44b0b54a9b52038aee1962690c6731a4147ae19b91e1aa3a0e6a7bfcf7f1bf547061e484c8a2db13b421f4f859f0a25aa0dfc017037d45360dc8566a19738dc49348058c6218bc64b81a117f110d6052803f127a431c46c90cb224210d448d827f229a091caf088f1003a10bc24a89fd027211640c28a8506a614b42998535100a195c04086e10162037c39187270f9a141c28684d107ee10fc0638361240625a4954921b2b1e187a8a6c041229910d605282a115b64ee41218533028a10d28a6d0c5125944862098b2ca19749941a9845f1509431e62e8029217f02941568465244a03e20f9d0bd00be07cc778861aa17b3924778862493d309f44f48d8ca14317144b45071881e255a80bc7af14722c5c3e5838b1622143277ac0bd25053a967528edf815e24b2752c2ab055e09cc73dc9571296103c732c90722422362725c0db1f26142a71fc94b165a416c32e8a632625380e1098243219a02940f480449bdb255c3ac80af013a2ce4289880495fb39f457e94c89b730b5417c8cfd1eed352616a821f1106532467bc017124132663af8f7698df19c49d94b8b897613544904b818a1e18d25b5d4610c892c6e8bf86449507115c49e45559b0620fa20bd625107d0d1e2ca8ca4838b0d1c0e28971002e1b8cad28928838b0d1c00b81c509a2105c4ba9345123251ac6dc441789a2005c9eb86e32b4a453420b4347838a134400b834712e625ac80d89650b8a31ba1a3c1c509a2005c2aa8347193115564b7891528d62e021a3c555068d25ee5178c84868f134400b93d7068e29f4417c83f152a3214559434789a2005c4b4894b117a258497d933f105e1714abc8d4916d60d1c41183fb1a3e0d9474a8db68aab005c371867109762a0c2aa41c589a2005c0e2897b12de25ac4b689150cd22c6c57b8281171625124bdc01727ae25ec4b889190502005c4ba82f90b8e4d14af2497b838a33dc4948017163613449eb86e3229a25ec49694a7107e2a546bb8648882f25ec20b864699ef071400b86e32b492c6e00b86e325bd07162688017163607144b7896b128a24543348de915ed0716268801719322c6c0e28cf69bd320fc1408de7952a2a4267bc017271a134467b895d12c238e44888db98502524a67bc01727ae16542688cf7182e529a67bc0171259105e40c8a2d294e24b20e2c0170dc619c426881c50b2633dc34f82e1082d2e2e5178a90882f1b8c34f82d11716105c4ae89611c72517c68ac6692925105e9eb8d15128e25cc4818c1d0cd24e6441f883d19d61d4c20b82249a2b25ec6524cf78ce2005c2408033059a0b2c863956499a7252c65489609807203c4a34b1b89a2005c58d938d0aaa300c4b64555802e1b8c2aa4c0392ea300c4b84555897619c42aa4c9992ea25c49a28c0392320a042e3949297174d5ca4d93d7183a3ff441f895d152a4fca5c0d3f3145e474a58dc679002e1b8c58d896b12da245414084bb287a121434f8901164f0b447b54b1b89a2005c9eb8b1b12ea25c448c8c1d145e4fca58dc0170dc619e425d8a83a87a121434f9563219648ec4f38ea50921289613f88d4939b064c29c49979ae62eaca4a49778ae240e234ad115217d19d60c7886689d7167c38044e5860a1b421cac5a521790aee65d86d48387179c36641338a1e4782072c5e32949005e33a84e501ca005c0db922303860064099856f0a1e58a431a848b0926545400b80e5036e070c099856f2c52143c27286750916124c76b8e3f020e555402241338386005c07280192972005c07281b709ca04cc15d85db03864d6c2e1801926c2392c1ca44078aee302a1cac949128a4eec8f742bb8cea1b54186805d002e06dc99b94e68267005c0728019036e04cc27282bb072a1b0458d929c872b039400b81b70266139433a8abf0d9a1f142e18dec8577039400b81b70266139433a86d10daa1b6c2e185e51bd9070e00b80e5036e139433a86d70da2070c0b582bb0ade143c64c9377091e00cc58542bb89ca039400b81b7190e170c6ca80191cc9070e0e1801701ca06dc2728c870b8619d436b8abf1b2a04cc00294b50351070e00b80e5036e139464386750dae1b44a9089fa81cb039449480e50266139433a81c3060a42dc36882bb139a13aa15dc675060a42dc00b8947057625ac1ca83ed07e2122c51289bd0162030c4cb88d512ba0d742ca890318a22db43924395842e42dc7b49335041f4a9461f41c3880e070c34a83950bc2083c6f446958386039427280172ace1a542f293d08d2b1394ab38133280a17b2203c0e5002e251c0e19280872b0394a0441c381ca04cc27282bb12d6070c203869512ca17145418395073248ec4bb9472950719d434a89651bce10fc512896b122e124ca4c92b3022a152c6f4863301ce03a48f689390a5e480447687e38fc63632203c4e50266039415d80171ed2334c931899d28a2289215dc6d925f9070e4ae8017128e25ac0e18a25080e0aec7b480b1122e005c4a386752052300c17a88d50a9609fc2478495137a4f944818c510e4a1c8c51c89a916f618a412844078cea0c240898b812b5d070e4b58017128e19d40e182bb971625920e1c36f06da3da4088c1130a4d039609984e50cea0444072840722da))) (q (ReplayFast.packedGroup 6 0x2c54443818b018e54bc00296051762563c3e985930b5616ec04c95810db637b4329843b048604dc0404ded8ae602646028f3b042a3fcc1398ded0162152c755867b25e624243ca863f05f209543ae8a6d123e2dcc4954eab85be0b126f6c0810882042c27840c78ae6143c58a82152b7e572c02d80c704164b347558ef12545062e2b9850f2b2615942b385c30bb6177c90d80c7141e3aac2dd853703160cfc6f64eab842a040c9d1418b8a1e15cc29b8b151e760854adf95cb1de237fc36e818b1d563fca0c5c0c7042a117c329843706ae01040c58175021e4de26f6c0c70a1e221c3308f3b042a56fc17a8311062605cc0b5867305821104040844925064cd40418073127a25d46f6894b11e2236400e81851cce43dc029c05301c101ce31f86af107e210c37a8d1f084624fc465818500e54cd6941890d1236243c48c8c3b081e3a0435952cd818e15840d292cd0c7140e628785730a6e177c2ee90390662001c2b381a5108e032c966c17314fd4b0621494249f570f140224fa9907e3c4e3af904e9d5750cc2878f33162a08f4ac98eab000a177c759d58f0fa53aae0638fab088138ce2bf8a369c5b4054570805d23c5344e8e889752a321ab252fcaf705f21d3eb03883e819b03342688a0101621d3ca6484951bb2020c52f4c3b89aa243a52fcc3b14be344a3a7d2c110610336331845f1c5a020c217849515f9029e22f80a7085e10c41e2835900120cc475980cd0dcf05c421f40a788be1b9c268902f140201d496280a7066201041ac46e788be19741398cdf1d5638cc3a78a2d0dce25d446b8919120a061417c8f1306511b9e719875310621d5c68f874f145a337c22f865d04e63aac37388bd127a2364483891b05aa11640c28e531dee142c28382f707f212c44dc46e78106337c22f865d04e606b47d4866329e6198c57b8e5916b6225446285a709621b9c9664e3399be117c32e827301063aac71982271f5323f447b8905118623cc331818508b20be457b8329107e210c2ad87271a3e0384285850706fe19fc28c4eab81061dd43b88753145a38cc755890511e6198c57b4eab81063aac3ba4f1385aa24649a28af69c67241c5bb89749c5b557473e883f0ea624ac689cb7711e9337e22f933527a21b5c12b865d2abe28dc13982a519be3c4c68984c309761a5c3468e2d0c66144c8a8843126fe5234500836f09a213c4719892d271a4cda716c45f0c6a38b424384f102e2110c1b68359086201e49624e2d88be40bc500836d00fa0d649624d139e26095caaf93d10dae117c32e82a519be009c1398a37266a416c6ec8fe51f5238b47ae833106de0d640208043014e344c03c84d109e2016c10681d90abe18d49258661125a4cde8ec883f0ebe34dc48452c18ebe30eea748c3aa3b353a4a614f5d888610fc0b893369c5b06ec8ec835922a238b2789c25727a2117c66f8f5d0a1e0d541a98f131bb24dbc0c792c100894dbe1a9850f0a7229dc960c09b15a93c4e4fe86932bf5337e22f82570cba0a94139955f27a21b5c99a8f131eba405466f8dd9210b4d8c8f14cdf8a9602c44fe86970d1a1a4c0c785390c660b349b6938d19be24b27aec25727a2416c4fe86932b8d3c4e12b955f08be28dc32e82a510b5337ea358cdf1c97523c3574cdf907e1d7c61dcc3b1211216e22f937684af4f4436b933508be15f4328857710b6440c12b80c31e0e32b480a83ef150a558c82a84f1186a0c4c0e3826e84af117c12b89fd20b637640508097008a0d3c56a4a7d9eba40ba12bc6d726da117c12b8443087e02c42688cdf28d629f441f88410ebe356484292c11c9623f47898910a583537c48081891229421647b890b1e270be40c44cdf92de258449e8969080617142ca85fb1002201c2ad8c6b1a3e14642a1833f14c22e2e24a905a84af010c36b936d08be0d847ff905b2ac6125412b896f12c224f44b484030b8a150c2ca8cde84af4db4a3582571e2619a45c586ae9e2720fc4208c6b1ab2150c4b189351c97100cacf4b8b85f2537c487890b258213542018dfd0642499a42dc57727a215f436b933508be392c82d92fd092a27f434b86931e260634a55936d1716280422184d106c24e340f681fd118e42144b78961127a0614201859510b54216a3590849717392c82d89fd0aee117c97e93d10ca21a5c9d0818d29563c4c36b9335168a05c48178361118e4e349b68495125a51ac5c590859cfa20fc4218c6b1a3e150c4b18f171269392e2bb93d10ca215f480a936f1c96084484289fd0d2e4e82842d3d10ca215dc80a80c90422376405290851b764e84022508584220d3c3b64e4b8aee40542be936f0192392c8178fff0082130c0538dd89c97117c2be8577202a4dbc19f93d10dae4cd42688e4b085e125426191511c8e46744b78961127a236478b8595210a1f32725c0c90162020c053804122a2391c8ce896f127a2364483845908060a2c0c28e4a9f533f3c25d86711f51405622f9014a7a3117c6ea865b20c615f42bb82ab054a4dde97e936f202b4054500536f88be4cdc9b1c05d02e24d5e570902ea66f478c066842f0012130c1ac53358afe4c8636e8dd4a5fb10c4962807500124bee500934d08853e8e4b08fa312e93fe64b08cd31ff14b7e2078edf12ad4b6620f841b011212ac46c957112e94b0e48d936d04a54afe0c98044a56f) (q (ReplayFast.packedGroup 6 0x476c2b3542d930e0db40d085710a1e4724ac953d3878a091ca16842b09914b8673e93d31d6a4b84aae546d854a3862a26c3910ba61642a0cca710c8d50261a98433006614f29edc8a5002e22f29d1c6671236005c48753779bb210c41aa84cca5bf115c326522b8936125c48c8cdf121947ce489891b26da172c26a866b0d59462e201801d030a1434875c7cd15a62bca7b0d44523dd3a9e23290bf130228148958dd7878a1332657cedb06da143c2b788a30376310a5dfc019121113de5df84d109ee02ac15582a10ae61b6c2ed92230da618bc33b93bd2c0a016c62bd2a72b021024021820a89ef32bc5df84d109ee19f405582ab054209cc88580c7274625844788185140224f40588459003a037c62b8724977f13dc88580c7195e375c4b08185177e141c22c893c9baf32bc88580c70ae6005c6eb8ea717862532753c573018e442c6578dd710d611242ed86db1bf6164c30d83f70a0a1f2c3cf8ea7081e37549bb4ea78cce1a14168847701f60bbc1098e898cee0b326ebc86b089247cc41a4caf89ee02ac156910b018e15cc46c88cf195e005c36d886b106223346ea84490dea232454688ca995f02ac15680c7292a233a5dfcc570f952ba601f84cc89ef15cc063910b01560a84155867d0d4a4e8c5df84f7055a09cc574809d17c632bc4669409118932be3318caf1876242c753818508b255fa657cbe30cc619f4657893111ca4bcc22c8185003a1a04875883109a21c9c6eb8a00995f18fc33184d51ec21ac48b48bc31062156c22f8e8897c7233c499894d1222061422c93da95d315cc063910b01560aac150867d0d4a4e8c5df84f717c626745744be38a26462c3d394090f7513de33186791672144c9158be3107a29b434282d109ee2f0c3dd44f789ee32ba915c6791672144c409944d013a13dca0c4be38cf22ce4331863f05f2144c33c86b10d5e13442e1946d2742027427b941906f12efe05582a1055a09cc8858bbf105620d45168d1f118e247444c890908b206142868f7907fa2f8a5dfd10b018e0bba055d27f25be24b45df92df1256031c5df94730ae6442c96f82ef105628b441886f52aba49fc7f980ab1e76009c48f8449118e24744918185184e3cfc041922b1c961abc108948ea457170c35594a705a2090c31982152455529ea6888370de60cac19481fd04fe0a544848b4311bd4b7e0559473177e49fc7f9910b018e00648e8844925be526c34088310ab61bd4a5384d5165a334c7ea54a7927e24c45bc894ca93725d426a8954a5bf3a2c26a92f28157031c5df94730ae63fcc224910b0156252479d88cb030a141c3e58a6d26ed02ae2b980c722163fcc93f9473089202ac79d88d919a6061428387cd0dea4b7c20d40ab8ae6031c8858ff3177e51cca4d8449015628e437a87cb106214144dd83ad05de15cc063910b1fe62efca39949b0cc61bd4418844914721f2c76287a90efa28b400c92f3081e11d41c8858d1efa1aca055c573018e442c7f98bbf28e6526c33184491e7602ac21194a7010620f4536868505a2090c10982ee81575314109801929920d1446780ab1299532646489310157061487b850701061f2c0558242a98b378449154a79e76106c2118629081e020c35882f5294e39f41088c970bd61f1aa53c2f504260064121824520720b7464b8196a937112479d88d72546061428387cd0dea106ca4cc40f125600644aa5495a2162f0aa47c2f5192e516453f547388be3fca89cc01d227151860c288c6a743588c60f80592451442e2b9910b15b6117c9d051a7a30e469aa2fce9f12e94e8688582a1177e4e82a2cc87300ea1f1a402c80524ba10e4247510b8ae6442c1558a37177e117c9d0d3a1250551468b98918a89b084c33c863523160de47f2915ca86f1b6c6ea54338e5a037aa09ca2d16394ece31793b2a487144c921510b892a442ca0985731076536c6ec541388be442a921c33115d1442e88593a325c24dbc48f84971241442e24a80170db64a0c33792429e434e8c8858449018e4dbc97085731e76504c46288d91196233c46688c9163a103c7905413830a5014486894b27b624faa02c921081e06144968eb509aa141c3e687c90dea28b420d8b1d29e60d1448553a38ae63cec06393a3250647449ee9405129623644ab844f081e504c7458680a827252c41886f519a6106aa02c0c70ae63ceca0288c5119e502446654058ae63cec7339283018e0614a02890d1876113c28387cb14da4cd43405405a80a250449f94098b364682a02c2f90c7e0614227806f163a2bdc547894d114a2394a02850d0f9629b434085a717c5501626888a5089e0614498801d068a0ff4a02883527f950163958a1323d20e1a037c83d108629b468f91930d02141c2869191075a136403753dd91ae24644a4897512aa061422793db89aa34ce6998b1ca747031c00c93a1274620c4a2c53a38ebe2424496904f11bd4e8600c94b89e433c8441f5377978625029b7c2130dba19cc81182e10d3a40fc4df50f5859a0b1c0b590f4a66f523c4964bc592462f1449553359d4e2462745ce8b12e94bce4a6859b12a94b3687b841f254724ec1a2895ea0730be448740c7818e40e41b68edaa0734a8c063860720714a8e06385732a7a302c41d4ded834a53fa59bd58f166d1f4e02f820a83171f642ee94b4818f15cc2879593042a) (ReplayFast.packedGroup 6 0xa347bb418b8316206451680ad1ed204743db8daf112e525c3b683248f6f001c0028d7317561e9e17a82f90f6a204c7a182708edb062c40c8a2d015a3da408e8007000a006c5d585750ad2170c6d644fb8cd238a21dfc497081e3c7a0d4c50f0acd062e0568f6900c21912056c005000e062c005801b10be20549c784632aee3ab405681a9296a15dc3dd8aa323e906a60568005000e062c005957710be205419281a90f6e15f4abc87ba83534e3c003800510be20540db88a7092e0efc27d84631d5a55dc0c5800b00c21db2056c3bf09f64e3c2318ead2aee001c002885f102a062c0058061035206dc4538497015a47d43b6c283231502b600380050eda062c00a80ac8edb4e3c00280070316002cabb840308c63ab442f881500c219543298185035206dc3b688a70f6e125c605850d1f161f3437a904883530014003885f0316006c5d594b50ad2170c0d4476d84e64e3c2318ead2aee001c002885f102a062c0058061036e36c48c543bf800e00141df90650ed90efe9c784631d5a001c002885f102a35cc5d58a0f1f1602240c5800b2aee100c030876f054a47d40c281ff003a2cc439487271ab22c5c3ba87cd17b20e244348feb0a1646a4169902c86af33643da418baaee001c002885f00c2001c002881503161eec1a283570ae606dc453840f228a001c002818b0f760d5c2b983250afe47d440a834510aa13ec40887b523be4dbc7c54357800e001440a818b0f760d1442a84fb00c20d5c36e86db18223d8ca2a8c65077e1e9a632c40f18ca2c721abc007000a20540c587bb068a215427d806106ae52fc453840f19da0c943208dc71ec618246088667094254326e3c357297e229c3358007000a062c3dd8815068a33b4192885509f619042078061156133b6207885509f601843e28f630e2618fc3358f8b0cb20abc5b18ead0f523fd21abc007000a0d5c3d38017077f02bc3da4357800e00140c587bb102a0d1442a84fb00c2103c62b84970b86106c3d48a2d14162c747b187c51b1a0c920c5c007000a205442a84fb003600540c58579064a06dc453840f210e3e2caa983571822199c1df864118ae170c6768d8c877f001c00286db1ec613546e343578af21b742d5951506ae0efc0218dfeaa2b14dc29f862f0cb208e434e5087800e001400d818b036e229c2bc8815043e421c24a84a110221b742d590230d461a6c4f0862f279f0d5c29b5087800e001440a801b031606dc453840f10aa13ec19286410af2018484388110dba16ac336862d2a1a294c19f85370c5e4f5434e5087800e001440a801b031606dc453840f10aa13ec19286410cce5522558c4972a192156003800510be001c00288152a422ac41528d731756283c7c595151d5a022484381b7000e001440a88a7081e35cc5d58a0f00c2006cabb885528f215e462184f1279d421e00380050036062c8435521800e001436d92610f6954561538ab10db63d4a030c005000e0182558c007000a1db410b8ab0a44b0be413a9224932f0a344cb8812a7bb16ac5f8535f94da47e28bcd1790cb545be15580aa966b3de4201850b166a1432165c2cb1a671c244d8c0af12551c2694193dc8597246469989b122de15cc7f98709059610ba8b7c8ef11ae25d417c896d1e273fac78987749a6734cc1558e3326bd34ce8b7896721d215dc15786571a661b828bcc65d0afe1b828b7c91912ea0be431f91790ebe45baa7ec01d25d926c64d88974a9d310c41e28dd88e13117c32e8d330e120ac441d8431018e5052699c57311ae2464155845f0e1221ac21784311256061424a893b014e1164aad867912ea2554a4d8d328e1324642b982cb055653a43f881ad04e6235c2fa88b908be2c544358c1112ea06140a482f9125653f433c8955163a210c4228d1f0de60cb449d820108b23de438454fd88be18d4a298079258a0d4c05354e985960aac287845f10d6029a165c2cb013a0ac2165d4e9286e0b2aa74c51310210b2e48c897511de09cc46b8083056208c40c286351276116400e80e10e4628b458e892b0cf22552162c2cb0c620b12a73c28115214a2e4a584ab12e92cde108920895934a8c7ea89548e43158c94596008c3323dc20988c919ae005c36b893112761864824866715922d6a267c8f7099e118c4648cd7002e24c42078497209219b464a87b30dea1bcc4188b5b127618243378721126e483c47082f51fd5133e50a8933099e2abc49b43c3966e563c2ef83c2a9b710f40b8952ea9a3121ca9781710885133e20984cf11ee24f466b84630cae15dc4708f531216247405789310cd613541448c7899af24f447b8413119224740578931081e26be24b878789aa3252267c787035a06f426785c30cee2f7c4e98307158255da3c3c017126219b447b88e10aee1c8449d8cd72a8e2322390c577002e24c424b840f0cde557c56088c9192a1344907891d03860c24abb4181969e470206cc66d003a100c24b840f1e2e11d480487cd071e0e443938791135e1e1c3c58721136e060404380fd01c2036414180b89e4302ac88582a11e412a8e1a2844f08062a8c83c46e784222d144ce86e6a993117c15690bf298b028c83d413d855a084461a8eed02ca04f2a53c93f12aa47447b854958aee084494b92ab15cd523e27b89548a9b174444b883f0ebe31ac12a8a450a9951ce2878edb23b7))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x319a78fc5df0bba0012756c971199a25ca701c01712a2196436b818526b63dfc4b640e781ce009a6fbc29f1dd9376e21f8dc7888236c605e899c9ae7121ca6d4d6f86e22b8400492c49a7f16ac5774d21816237da676c40f1e59000633780010ea234d266cc227044604ac7c046cb853a1b2c4fe8ca69883493ca1681a1130e27c40b7826d06da51fa608c4570c89062e27784ed03152eae201849b23dd2c2e1e28b0a96bf17dc1974adf8b8a2512069c3c7085902a605480d2914f017c18b485f868a23222f4c63d0d662b7c35840a985c2084c054885f249617a403d8077048621e632992e68bd3084c69040d38426204c17086730bd246d41bc821305c219cc0698043007e13246b745e98bd202a41bc885f0dae084c1708673013a117c66f831316be0c5c166805f00f6376a40bc2a104850de6054885f0dae02bc440917b22ba3cbc1bc45e98152084c1708673102e01dc1ae80d28153217c36e881304260b8443c8ca70bd2229c5d58243169e02a25d5c85f114e17a443c8ca70dba084c17082ab151a2d3ca634adf8cd6172c4a84a8d83d2065a453c8a705c2084c2f488130ce646d2453c21310f2329c33991190a5618d22f4c85f114e21e465382e10ce617a470183c720b517a610982cd0ca610b421783c70bd1229e43c8ca710be084c1708043007e16dc70186b50ca6558c8a8924a90f3217c36b821305c219cc440922c90bf0b84339869f10f2217c00b8881897602ba43cc2e10ce61a7434f83c90f4e084c43c80451ebe01dc90a4879807e050c069485f85c219cc34f82132459204e10982e1055a41341218019013e025435ac21305c219cc40946b38d6a189c35948158f763202409d23d1115204624b8f170f772b945d647a785c219cc34e869f14ee0c9609c8f5e845b16846fd401b830a116428640159e7604f46ba81c70051003e173869c8017165449940078b2a2502002c005000e00548fa818b064a204c00d800b001e51e428788790b8655dc42f88211ab242ea030c0070f4e3d8c002801b0016005c0568f6900c222048cd400f800a001c00d800b102602b47b48061001d006e3d38f63002e229c00380050036062c192866d102602b47b480610bb655dc11687d90c5e1eec324881b14722a9456f88110db22eac7c59245249a1254546881497571b6480f8223102a0b444ff4adf815a3da43d38f63000e001400d818b064a204c03085db0fb2457c3dd4997896621562cf89ba872b0e544db47a7800a2eac0038d7303160c943d380ad1ed200548fa829710be2064516811d0cd221542e186b109a24a7242fc0ad1ed2018432448558f4e1aba426cadf0bae41aa0c5c0ad1ed20184322882113aa062c7468f62902700548fa80ad052e3da23dbc5c51851062e0308007000a062c40a8017114e103c0568f690c8a1ed640d876f823a4602309c645103613ce207933c8317062c38d4411835e0d5e18d82ec8317336412586770316304400b835705a200540568007000a0b547c587b7238e3d7c79b861304864b6c15b4357802a47d40568f69050a005c4538667000e00144409418831700548fa80ad1ed2018400380050cde0a5c326882113aa520c3da818b297a48cca4b418b800e001400a91f5015a3da403082970c9a520c41089d50db252f40054015932e062c7b18007000a02b47b480610c920d5c40c89a9002a02b47b4811d0ede3a6a00acbab000e001400d885528f206a47c58191132e204c40a80ad1ed201842798811109a3744abb8ead0c9a208c00a8d1f0af6002c208818510bd13ce003800510aa51e40c58f63002e02b47b480610cfa191400a857b09e619dc8e3863511023e3200ac8250de62154a3c8f8b0322265c00380050ede00545d581db03b20aa40fe8fe91d5906a62b881a8932f06b40568f69000e0014140899690ab062c7b18017114e215460880ad1ed20184322881b14da37ec42a859b18212fb640d8aa5051a410a434c1e50419217e2688aec90ab001c0028061015a3da4af98007000a204c40a818b1ec619bc0568f690a2e1dbc030801517561b6492689ff1f160b4490e828d10aa27f426181e303b21924a2b882513b61bcc0418e531a123ab242ac18b1ec6001c002922f0f69204e0c58f63002e229c24b818b1ec6001c0028357000e00143da8007102602b47b4828103163d8c00b88a7081e01840028c610c92020c40d8a3914da106c42a87bb068a55da42ac007238e3e2c0c58f63002e229c0c89119048e3104608481383163d8c00b88a70cda062c7b180ad1ed2005c453876f081e047487d476f83163d8c00b88a7015a3da40308007000a1dbc17a88131822199c322881b147229b43cf8855102a103c250910f23262a5c3da868108360b447c58cd90cee0ec466d86fd05ee03ec694900907b2496242ac0ad1ed2204c608818b1ec6005c0038005003635cc59188811a7e3ab426888849027062c7b180ad1ed201840038005003635cc38d8cd9050219244118d1f102620545918d3f1d5a55dc2688185110a2bb424a922f292d204e0568f6903163d8c38d8cd905020bd403080170cde1edc32488250de6208c68f881b154a229c79c849710260c7418d85070a1a13449239131292d204e0c58f63002e02b47b4871b19b20a0417a80610cde2fb43dbc007000a3e2c8e382cf02320b7c163476d823a) (ReplayFast.packedGroup 6 0x3774a53904297c71a9400c8be301520aac370908b1bba2aa490191011e7a312431e8814a20324dc49d893306ea24d2624d1cf0d4a3cf440a8ee711a636740c28c489e7b2544a53894c97c723ec480866b1e621f343e486f5145a2bdc47982a511ee112c5f186ad0d623d9417a954097c718f461388ff188223f2128c019092a131c33980a904a21b7436b869717c623e448088fb120e103c33584d51e621f2c3e4879f145a11dc57b80fb11e6085c16482f51f1e1aca798cc8111ed2f8e5f18019098e094436b86dd015212547988e651e7a41842079101192a234a830c8cd267a113c0c2862b0c52141c3e687c90e4e28b462890610d6202c410b82a52275440600c8495098e02a412886dd17c63cc436b8e651e7a1a5c339840f0cd644045bd88c919021f2c3e4879f145a11dc83080fb28d1440651c87cb19021862830caf728ad39964ab88d9081e0a2c7324f3d89aa2544466861789aa229426d84d9126202241458185089e100c5fe8ab50f9a0d043a986169e632f8c00c84c704a21b5c36e8495055e118c70c90e919ca410c79884d5114a2544498894f0b96112c201863d18fe168c8d7925a9e63255c49e8cd3081e29062258a4099cb0064672896f127a3fe43e68c8099cb33944a88931129e25342e5844b080618f48d7959a99cb19ac67288150c7a53e240ac963126a20544ac4ce5907e210c37a8d1f1b3a3204672863d1269367649b8bad12b53396207866b1d7d2f8e00c84c704a21b5c36e8495114224fc4a2894b0cd613545f182af08c624bc9dd8e1921d225044a1863d0b96339493386ad02fa060c4208d591e6226e25f1c019127e131c12886d71296135433586dd128a1a5c33984951b3a1f245f18a2d0c5238443564d9d89aa41825f1c019127e1f2c3e4879f145a2c744868217054a5124864863d004e250c2bb900290230b34163816b062d094600c84c7015212541288811113715fc6ce908b0c12195c224889b127e2434465894b22ca2c7244dc57f0cae1124304908b1b3a515c66b8f3d0c7e0be45f1883f10861d7c68f8e9511363b14283818502fa230c0c4910101692f8e58e8af70c564cf2408c2510032131c054849517c6133c8458811054a515e48788f328aa2312408c019098e422c5f18aa904a202a424a8ddd24ca204449888f7119251562078c94a71f49944088cd6a4cb49944674811a8aa4e3c480881111f54e3e1a2938f28ab234c40a88cca71f02240c28c490845133e84584cf17c6094400c84c701521254554824b26ca4e3c47f92470c821f346358d5b0a894e3e0448275192a18a42078931129e25440c28bfd08061f3455a872718d603841bb8cbca6cb234c46688c9081e320468f9004a5c32d3c34e44cf8032131c90182af17c609440548673092a48fc79e863f05f24b8499e866b0d6220fc42186f51a3e491c5bd8f19099d4cf647d8c9511994b86315840f0d6224c49b289509e7b255c2078f3ca47f2b0486f923d86120c1c00250df9582437a5f1c2510032131c3398495127e25145f19203054a0abc48690610f9228b458e894b1582517486fc6d1247e3596277800497c7250c12884951aca2f8c4864d6584a2250c56f8945092a190484590611aca1f325f1cadf128a0a9457593bb0cb6001c22485fb10061412128c019098e02a4339849509a2094447c88a1127e134c26a84d7129635ac368908b0c12170c17a892f119625145fe87cf0faa356437991f705a6394a128c4d10032131c0548673092a2f8c6b584e50da2170c0fc82f5061200144f883cd0bca277c2688aa9211648f4314840f088e23ec498890f12a2233405894b317fa437c128523da47a1ecc51c8a470e5a1bcc3e5924724b234b4802c8cd118a40144684d2d98a206140ad8e531a5a143294ec66d2af949664a8891512c640163209004a48f24044618bfd11ed48f69fc921d112223fc48088c311f623dc320840309ae554400d87cd0f9e1c9c6358d59197a47dc0bf8087245b0ddc211521d96f655bc46688c911a6234444484d70c8246043ff91f697c7006426380a917c6255c483908b11b2412490aca390f961ecc529893d092a23646a98d9d2ad2246a6a9c96f17fb100c00d4be38032131c0548673092a13540394aa988924224afc407391f624c4225807322363d4c5758951119a549482140739262112c26d84d9114a30ec81c8d5312a255c44668089030a2aa416882d30d3a16ac5f18669068a2ad403983fd17f9354e81c8931089622942019215055e2334044818515522ad41698d52a42b24c4225865b1bba118c5f188cd068a548a904cd1f1e2d47d626a88b6a3bf12f40db409b8136015203ac43100ea4b128e3c67913020b748dac2130a960b328cdd34529f1344e6898966a2f74b84496515d84220a84873805b02de069c1ff4fc9810608ec7e4841c96cf04745b3514da512016c78151458886536c21f50fb813a0152843c5390a6e064c1aa80448dcf143c5c088870dcd41ae9ad8ca49f17121ca974f698ae23da2373c6e71f15419626a893ca087258426a894ca03f4eec28241cb839645327fac99d0ad6373c0384f8d8aca53fc2f74f8b933a110a7c0c497121d3dfe23384409b9f05cc6e74f698a1e482202cc633042a53c202bc5c712d5015602a805900ae00127b1c4a112952d264a588f111b22d244834f4384ee)) (q (ReplayFast.packedGroup 6 0x258234cc0510afe15cc3048de10d32244c4b489250d6f01442b98b01129e1c4c35b89428d33182434c8e2f00a215fc2b98de119a6246c48480510afe2c0448786dd20461c4c24a95a9081e29061a28a4099a701442bf8f1b0ae618249b681c9214e24b43898cd329ed38be028857f0ae64db448388f305f22a7c12746b788960d14511469980a215cc304936d0ec2275434c8907276e151234cc75d154a2a8436e80510afe15cc3048de126da3c6c35b86990a360b442c98e2f12111ade3af883f0c122c04028857f1e86239447882f90cd61ada7a1c76113aa1d0c3ae8aa11ce64bb41bb851e9bc323dc470890b126a275c49e4b0180a215cc36e8b01036d3136626890e8e271b74339945713fd014636e865708be0142039d2b31329014636e865708c61b7402886570892196433986710cde072403982a10e263c846328f5b129531964918921125a378463288c49bc337845114c65892e5012511c49718c901ce36e80510cae112433986710cde07240398a2311363d0c4a6893111ca233450c893e9e87103c48f4c63892e2bc2626c94d1262239447d88cd1e8624fa511d0bd123e288c49888e511f628644664a23923a125c53c40738cc2446c496890900e6247c2078920913723ec20788f88783318c82440738c7e3d1c49040518dba01cc81180510c1224b2028d3210dba195c1e080730d3e0b4492290230b2607240288463123a248c48f83450a321f843798a2311e9014635293210dba0f044df80730d3e04dc92290230b624cdc76186a5113624840288491091e0fac1cd84e70a261fe244dc4d511ea247c93188c68103020402a462d80a2124424783eb0736144c6e64073878216cc4fe89bd0392125436e8657089218b462695710c12226c0398907129641c4669921525b101ce36e84d500e624fa932c6cf02e635aa626c6090c5a1b7432b8c4d08c60ac432c4c4d8782072431686dd0b6627f44df8139137a00cc24a85931d8642f4a348c4ca2f7325446850bda08649944a0462d8dba195c32c8273078216cc4fe89bd03920a8405487131606182422484951e4218b48388f5b081e50144665071a0e2252a316d36d271a4cdc3168da9125a42f41278c3aa17b4db49c68739107e45ea4bcc2ab04851a6611188f287831b7434d869d028a0f049c3804487831b740a2804309860f046ff82510e260baa0e4c6dd0af216ac34c90bd0c5e196434d869d028a078c02283c5078225e40e48dfe96172c2c34d50bd8d3215e42d5853903c21b74a9195830cb11a662d585790dba42f42d585790dba18bc34d86992709559e0fb81ef0c39559610982e10ce644641668077026a1ad2aaec0fb0589554e1cb8054aa93166c4735547842e3bb242fc85f1195476e8ed85628de31bc45fe4803900642ea8e0c69f23821a72970c2e925c1420e10b88f49363005c4d841e58a1e0aac0c8897703be07948415541a5064cf2a9bd28329363b9a946c2952519420e0c8908282670db40995531918e237c48e8e67231554be26a8ee6817702ec1498634aa4b02a4490530f8e8627540da8d8d03fa170cac084ed13de19dc9874ee58d363b9434e55239a7e16ac36e85792b9607ce85e81f30415350e2878d429f533ea458e55218416187aa8ac21500a953c604f829f04854f4e9e986a08133026402a49cd8b6e2732a6dc2bd123d531ead8883ea97f0a3c0d954b591c6413c48652bfaa3e08443e351ab97fa0614236850a899f24bc4a188cb036e24fc9dd818522aa252c33786d7119606144a288a1099e2ff4285849d0932135c26989b8899f251448687cf1ab217ec2c9891f099e1a6a8aac4d517793fa695f82409ea315dcaaf4d578ade355a10dc21b00a9372e15791aa89fb24b40d0857509fa3d446e582711fd249dc03d862f059d3fa67a882710aca3c7c062c0c500a9372e6e594bf09fa3d4464b82a311b20a944b9893d08ba09cc32488250de6009c17a81a10aea3c7c2b4915503b207f47f451558aea066c8aa81c90086187c1b78408992f06842ba8c97296a4972a5fc4fd1ea206842ba829d252e4a7ca5ad2ab17f113f60d085750a2613f414e821117f24a7a27ec5750342144c2b28f1f12c213f46e5c303125913f648385750342144c2b385651e3e13f4aa0892c89fb25cc14684fd12ea24b433982171406372c13854b38afe104c1528b2d0cb9529e2968432a853556c7794091812203820b1c16502c609c22e6c5cd285217ea1cac83123260e52453c05d114d525e3298440a9071b34367888f02e60012a3cd0c5047610bc1e28430a8bb02840a2842ea8af48ec36e84c320453a7e1b78487205d38fe24a8e3f1d3d3c0e27184e7086e3c0ca988004a883017402f8314a67b2ff43e692cd95a6458289dd13b120d4ae64e49078a2cb125c4ab513b815224b285cc4691d6a3b9c4934f3d8dae13544a54c49815224723d5c62b081e25444aa8f711299013e3e687cb0dea29b4966804f221d08361068be3003223ec48088fd120e1eac482822d155320c437a8bad11ed1eae33b801911f6103c12886d715521a6c85c88f6841b2f8c128820d0ce602a448386d7246d08362be955f041a0aac624420d8afa557c6ee80270dc2312410995bf2bc2064428782dd0f56077ca9592b90419312648292470f9629b4a204be38d4a00645f184d511f6254405482ab0dc2) (q (ReplayFast.packedGroup 6 0x4a7230bccdf00a2149c0db857d2abe2bac152946d0dae112402a85eb05ea185c3148a690c7a2cb44ab88d9127a125c6a987cd0dea412420e89071537020c6934a69926a23444a78963128625a4201818509aa125c2e3850d15761aca30bcaeb0dae337c0288527036e15f4aaf8617126a23444a78963128625a4201818509aa125c33685c724cd185e57586d728da337c0288527036e15f4aaf8a690cd2185a534cb2d12ae236449e896f092e354c54d89b28c2f0a9402a85eb05ea51b42248cdf00a2149c0db857d2abe51ac357883f108631ac68f89b312a2234c4a284d5030a369a106c57d041a557c02882a5004e077494481f123920152106c20d19be014429381b70afa557c5a4861714d2245448788c511e6242c915904918cb2b945fe4a698afa557c2938b492aa2083430b8cdf036e29a43ab8a470e252ef602881b724a24d0ca358e4b107e1bd43894b498afa557c013952a8c2f337c48f420d99be149c0db857d2abe094402a8b350dae185c106956b121a24fc4a5866d1e7a31e230bc0c92b31083666f8051036e02a436b820d16921b744a888a5119a255c5de84db09b23e6430b4bbd92ae19a44a7863d12a22334044844f0516061445281ad29f241845de883f095212b4201872701c2008e7ef80228dbb337c02881b7081e125c33690490b821b74469863d09aa3b9c4644b498dae337c0db87a9145a2d2446688d9189b2344606c4d5180d083647d849704192d263d9872d0f5228b436b80a919be06dc3c3894f12ae314444b80b12b3240e23c3c40f092e1e1c36e4b358ce648da36eccdf0d331b5c73245c191a2253c82388fe8a4f143c29395ef00aa149c31c86730afa143caaf805106da39a437685672b4e170231cc6730dae48fa2e0c6990bde01746c245278a1e15f4aaf8cdf00a2149c2b38edb2b4e261c01381e50d32111c2e080550c7201f458780370db9170610e8d850c6a017433795b88a4f014466f857d2abe143c1b687410322149c1b78d69004e4534139891f0b8229a6aca88c68e97134c23a45c1abf21d5c68f8a4700a2247c4938899123a231c3898185002e2cd4496452799be143c2be836d0e82064402a836f2abe06840dd92031c321b5c21b85270ce219cc36e45278dae18d42e0807f0a4e1b7636e8a390e27248448f88c7209223d236ec75d1212554469b8e7a8d33327c980460989aa096e31e8ee6842b084410a899d23b507261c8923480a31d2c34c86dd00a202a4555845f123d014602885730e26249438986dd0e963d4c304869900a215cc2bf81c9123e117c32d92fd067e405412d90a70cc235bc817892309a229a2580c459118d29a6496863d1819216e39380de8e271b743a58f530c121a6458080510ae61c4c49f8943129629a4465474b90b62d243a5869900a215fc0e486dd128224bc471890d0c122e1c4a588f91e8656a25a4c69900a215cc4a1885b9eb61d2e02885730e9602a449281c90dba1d2c42d924d0cde02a422f8e2f266e0d84636892c90b71d2c0548699123d1d2e34c874b160201442b9857f10b61c4c497893f11c6250c48688cb11f21904147801d03661cfc5528ceb0c1219ac5a4485b8d32247c02885730392216a624c413068a217c498904911ed1a663048698947f1a744f08ee48d6f022451f46998d321adc6248cd68d6f014434c85730afe1b7448e936f1ea6378234cc4130d3201442b9857f03921adc95f869901522c0420986b72bf2072463246b78d321b745c3469988262c040e486dd0d323d4c85e86dd0d323d4c3a58b0100a215cc62686b711f600344664c4d91fe003446846b7839201443a5857f08261b7434c8f532ba219ac1a2863d0d6e236c46084530112400235bc74b0dba1a647a986b711860a54561c01d068a2b0a35bc345001a147c46387df2046291c24a8bac8d330724028857f0ae61a6447f8959122625a41a286b728f51a660e480510afe15cc5808c4d0d32319c47e88e719a62442633cb0118ce30ec48d4c6798ce13544834c6780a215fc54f83450ae64db43a581c918ce23c433582f92181319e54f8f431a6e53da626c94d11ca243c4a78957270e23ea3a5cb0100a215cc2bf81c90dba3d1c3049071233a485495b92d918ce1d2c207890f189a2e1c44d938784fa3d0c69b4c4d8e96103c633805116023d1c2bf81c92a4a31323a5cc6700a215cc5808f4725b218242bf890d20e252d43b089d50e963632633c0510ae62c047a381c90afe1b747a98c6711364afe15092be98cf2c047a386dd1ea63d7402892b7039248542bf919d051e319c0288b011e8e1b747a98f5d0ae64b643049071127e29a6afc84d5030a247c811849514d2141a990c4d5127d4b664a7840f12854ade498840f125d48564a6840f12814676472840f11c53d76465840f11993d1e7a3845f0dba0724028857f0ae63b2c55592fd0e26196c80a825b214e35bc21f84d11eb935be6b78fff00be0fc41f180430b625412853c9ff0c6a27848a84f5d80a215cc3048713233a4ada7a3cf471eb711940e486dd170e196c34c84d1140210fc071842f0862130c7ff4f478dba01442b981c90e26182499b845f0cb609cc71783611e8e244c636891a9e8f249499b8629049e1d844ea8e8d1ce938be21f84431eba05c48f184308d3301442b9857f0392182434c88fd11ce24444ac8cd393ae) (ReplayFast.packedGroup 6 0x14dc31a8117090e56e41988b3e822f005c43d8331022e56e243dd1e100aa01fc249462d86f218b4402c0171dbd18b600b805106f202bc4918927123e171ca4844cf80b224b203dc96f122a297c480403788824154078401580f60de401b82a7036e19c42318f510186262c00a8fc100524cc42a88fb480f700dc1bc81b7002e02bc3388f5100f615bc2878b811e760874621407b802e0de4057803700a206dc7a8892700f62ed448f407ba66e1f5c5508a2d0ffe248c2ca81dd00f60fa631f8dae83bb23c476c893c80f72444486891526e6242a02cc92711be24742e38ce11b5d00de0288379036e0fa440290a3055615dc03d8017015e19c401b862d001201642678887043e009c7818a5d088e01dc1b0855f12f2077416881fd124e4cdc89d891f10f6248c1af8acb0eea06141954acb8f2234e46d7863f12152016316801706f202bc02885ee80f70de402881b7006e18b41f48017015e01ec52e8439214617ba267c017015e0a84267945900f615dc4028a36899f005c53f8a0f279a2b2a1f4c62d006e01441bc81b7002e02bc33883e909223e9c245807f00f6133ca428c0f186d2b5615290e8899f13440288379002e02bc4968927124622048ec88411ab23c5426743e9802e0de40578037001219c456a839b07d60fa49f58a5c95ab0ef44f086a08c5b00dc1bc81b7002e02bc338850f1f6a221c31a807f092229743168f2f0082355a43dc83f0ab62ed22f7c91f118e249c49188df1546247201bc379036e00dc2f7856f056619c402a8fa710f6122a01bc0510bde19c401b8b4f1b921a8201bc379036e0acc2f780368567144c02a403786f2005c05782b3006d2b460208b4f284117be0288379036e005c56895530bdd2b461bc81b70aee15bc0288379002e02bc61b45ef8bde51d49d091e08ff30db473445ef87da17bc892805b183e1fe21bcc4bb06f2416a175c14103ce08fc175437986f212ec6378dd886f30de456a8ad100a2005c4b78379120219c425d888108ca10b47e7809700aa4fb419a833109a21bb422189150162297a56ac45f097619c4a004ad188be3a1433884bb06f2014400b8881085a3f3c19f8f27021a3e7c73d8ad51bfa337c9b695d50b2a539417c851915a231526fec671054e1bb475e865c95ab19c425d842d1e4e043473d8113117e061c7e783791f3e045474285c711024fb456a84d10a2643c419886ed0b263e2c3288577005203dc0588dfd11b606f447e4dfd9bfa237452fc63f14bd37f62e381ff037a37f431f89109d0b19c425d801708be10b4793810d1cf6258466f8b2d91e2378449e4881965a005c9c6801908be2cb400b9345271a22040548661003201442168fcf067e3c9c041810d1cf6337c71e866911e225bc4b082890b2a3c8a73dc35514ee4e5a71ec669120d22fe00b8881003239c434f8465247622fc71e4b2da4a232c4589863916592afe157920283871b4455f81c31ccb0c240024de183fe16548188d1c962719945894b2d9cca494433686611962014436b8e1b121e2cb44a78de10dae4f42732d251196219b433080510dae386c487894f165a24fc6f0820d129a55e44984e2b966a27f42db904a9c37085c18284e50d9e0fcc83b920b1a1a0b3c172807b023132c6334866d12ad1d763208051120225444758a9f2302275c3ae87e512de093c2a2866f0dae32c26f0c66d0b8a24c43f188e49b671f946c64da78c824a1a6b7c6410a82241c7b292fe9a5b0a2431f8db8976f2edc4cd4d07892e13549c74cd79c42334e6d98b5a98f357e45bd841b10be233a006c8d71292003449d4c679a0e23625dec17f0946270c39246ef97561bbc4614bab85160a5446d400d920a00344af4b2d8cda2542589c66d12a92aee4b688d717fa24ea4d5c667175516f68ad88d2830316f40c08a3e913724047ce88fc8f0f125c8248d9d119e41e446447558c8231f236ed16512951a66334895109aa3a12304cd3d11a10f761ee88ca899f335c49743dd91a6233446c84970cda1822106c20d0a22337c0288527036e15f4aaf80270c2e29a41ee88cb127e4eec56f81852bf2133c8aa8aeb0dae252a1eec05119be15f4aaf8527036e083428880270c2e29a41ee8f5d081e226c4a8828b0d321d545c246998c5238aa1eec57d2abe337cafc80510a4e06dc1068511004e185c53483dd0f0e1a6446988cd0b8a125c36e8aeb26ca4fe4269921c8f0f24046ad88fb11ee125c201924708361f3c19f8d591c351a66824808905162544498841f0b8a100c19f85370b2617ec400875317090f7651c87cb0f661cb43d78d590afa557c66f95f900a2149c0db820d0a22009c30b8a690d32254445288cd126223ec2e28c51030a100c5fe850b1f5e2c4c25683dd13551a6651c87cb148e149c10685110afa557c013861719be01440db8497248e1e1c46988c9200a320457584d50d311e1e0288527041a14442be955f004e185c51c87cb092e491c3d986f30e5a291c66f95f9036e1e1c575925917fa325466b8d2d0cde0bd49074a6991a2253c4b1894325b224d42e0849718c9185e2be952b05562cda106ca690c2e0834293951b0d4a15f4aaf85270c2e2d241068cdf036e06ac02a805f00b60dc427893e325d62ef2534c5270c2e2d241068cdf036e15f4aaf8a690dae19bc0d5951b2b0929a69b6894b12ae23648388907092e)))) (q (q (ReplayFast.packedGroup 6 0x48fa4cec2c10c72249a20ac2c108c6105445fc6d70cad105679d890101ba24544b682c1002e25443338275236d02f605e9276858325bc06e891508c624dc20a8f3b214615bc014895b2992251416083450896288c3e3c01512a10b0620a8f3b0ade25b44ad8463056624dc4a283450f8e12844a882c1124d1f1e4b6895b26b632ca20ac0dd122a24044b7803508c622c490282750f8e22fc4b691cd1eb229b42068415128922fe23180dd0cba249c15995ef133a10fc22184d10162220403d42b38566154405e84428f8f037448a890104ea48144b7803508c622c415787c70c5e18cc28782b3017a11042218a0f06de25b400a94e32b2213c23e3c2af01ba118c3e388b1006a25bc48080dd122a481413a8463141e25b44b789270ce6514c45f836d12a210fc221866b09a202c403d4a0f9eee0b5467e47c78ca21f1c4a8892713e30b0433c8e9f28a60db48a247c7922a240413a920512de19ac7ac8aa50d16249c16a896d0ce6492ca29836d23b911fea638b1c881b2d6c9128367892a3dca18ac36d28e500d608e896b12de18f431f8963122a00d406ec2a708c63c144c5836f062a05cc06e8633188d0c562f5899c81bb118c4c5836f1e0a05cc62389f104323fd201ac96f0c7e245431e8963023a25ac01a80dd170a143c2b782650606249a132d60529fe121c133927281bb234c49b896f0c7a258c31f8915023a25aca4a88eb003a00d4132894508a60a5406e818500be016c0d181f9081a02c406480df05661c946b48aa106cd03764b7863d12c618fc48a811d12d6525447588d3052a24dc00e8211006a09944a284530c52061406e83150196283c6e7836d0ab2157ca12953d0c6a020c37080e10ce21c94771895086cf24dc503895a81bb25bc31f8915042204744b582a104ca251431e89630c520064054895112da1b84a1784d50cb2141c2b7804e806b09944a2893711a6114c4b7863f122a18f44b1811d12d618a41b380dd05420844a4a8a7f0bd6535447580b101960acc00e80050f8e18d476d856f23da54f419f8035052a061412180df0106411439240dd92de04744b5836704ca251449b88d308a618fc48a863d12c618a44808b850112341c2878edb0ade23ac2b3801d051e3bcc0d1833f083e1ecc39680dd01624c04223436792de18fc48a863d12c604744b5847f06ce2b6c2ac83fe86cf234c1b3896f0c7a258c08e896b170a15bc51e4b85920209944a2862920ad28f631f89150c7a258c287942d1de511fe4b7863d12c60db413289450c7e245408e896b0c5210ec53f899d120217ac8e48d070caa157c621905686cf25bc31e896306da099431f8915023a25ac19f835b29ea143ca168367087629fc621436784ca251449b845312de18fc48a863d12c604744b5862914c62b6c1398901011228f45c2426592de18f44b1811d12d609948178dfd1cf62672132c96f0c7a258c6fe8e7b056604744b5856f12b615dc475845f0c7e245449b88b109a211fc1e694fb06de0fac2718443195a254402a80b104c209944698459067a007419f8c73120221cc0418367052a03721b3c4590e521c9c58b87cd070e4aa477d8db706cd31ce1478f0918e511fe4b78dfd1cf604744b5863d12c6117c31f8915133a110c065896f0c7e245423f8217124d11fe08e896b12de18f44b18dfd0ade256c2bb88eb0c7e245473d8e85000a068c1ff8901133a32b4469828f08be4b1419f851f0fc2294c11380831bb20acc31a847f09e13a161598173000a07e47fa4e7b823a25ac31e89630ade256c2bb88eb08be18fc48a893701920864221855923ae09b44808273054e3c24469873f29f937f64b7811d12d6117c31f89150c7a258c6fe80c91402110c1f78e7b0abe47240b980050602249a73dc96f023a25ac22f863f122a37f410c86570dc2492c4934e6982e658126fec96f023a25ac22f863d12c60acc74f899d2289372631392d2956f125c55b4d079a0e25146e08951081e125c4b7866b08c6192c6ce87a91ea2258c31e8b629b83118c32580ae9a0f2514469844f043e25bc4939183003225b44a8820d1a0d355e66f879899c3197400a80170cb631be2bc86e0986f165c8f74c1f815e160a607d1871b652ed60c1850a961b117c53592fd158f117c71940af90b202bc00a85b9176a066400b801526b62204563905b092a1a044188833105631ac6ac8a2d181e25bc4b48b0d1279303e9ad946b22022f6c4b18b4f980e2d3c40f4bb5802a02bc00b8798958f00542e6d35b0b9a257a03bc07700a91e663708dd48b9b005400b8975277e104c2348881158e25b44b393a5183a3ff441f883d108231ac3858d590b9a1e62563c01512da259c00b8975274a4efc2098469110213449b5902f06c22b1c6e087e518d61c2c4008799a3f617ec2018798969f13441b0902e90b302bc22f885895973c7c2b443798aee0de2443d551118a0a2c479487b85f2241a088c6790221216605790e9054a428c3168577002e029a316c465055e43a210ac46301822162057c0af1ea206da057c017015e06dc10a819b266e0054496892b291620c43af890911ea18fc74d419b8aee0a94013819a86f30a940cdd021168607840cd4215836e45bc00b80af002a22044938923125652e473041178c66085200ac62d002a12fc26089bd00a20de40db8017015e19c42b7850f0b6e) (q (ReplayFast.packedGroup 6 0x4016062810382060202800c42f1feb3dbc04b4fdf92d624a433989710cee25cc33c895312723ed62cb85c713553ebe36b911080a7014c20e4f9d803a44d44184f99880625b2037c66300dd3dce3e395309b7309dc6dc4afd9cde2bf22f4c0dd0bd13d6e8e380189613198c5844e1b802e386a5dec08717791a5632086949e8f19f4a454f3d8d4a466a791c63d10993c8631f92249e334d0cae94ee58c7e5792755c16d21b537dea8a9502983f307c0df4b0f88ae2bb254ec10f25d117ae10894f086d3084c7554219a2de3c82084c2111bed015608480548207040c02a410f821e0152049c09300a9025e04b8054812b025402a4115822a015203fc07f00a901e603c805480fb01f402a411984320152004c00902310a4e47488d1126a45844b140c99dc2084400b80c909de13b4038836904d617ac21c82931a6a198435d867715563b92064cee10422005c0648369153a09ac2f580cb052600145d88d35249242dc3698661161e1b6c772c9291dca231a78ac8ef007624ea772c11d1dca238c8ce8b6518b53b9601d891c961f3b84afc821104d617ac1498d350cde3b845878ee51e2a2342772cee11a6a19bc5878ee5002e388278ac8cb0b7b16f44644ee59dca23ac49b801d191e20c4781c29522693b966478831106a2b4c68f8bfd11c2377614a907e961f005c46b896d11de24ec9418afb852a462a54ec30d00e10da61088191033a45c4964826a8193017c02e8ee10422005c6ee80b1019245c402a931503220da469a81a7087e19bc33b8b0f08923b6c3ec8a9d0106090c1688ee512a6251c47688d512d624e44b8910f15f64582772c6451036208453687431dca3c0c4b688ef22c224ea781cc8f1e2a22ec0d7803b1e053b9646588cd221e235a54ec9290c8a206c4108a6d0e863b9464788bb1e2a06bc54e81ff11a53c5647284a111c52a760d78a9d1e0707fc49b4ee591ae23bc54e893a9bbb3b84013805f00ba0844220927321ce064412084671bba577c32791fc9dc308446fb80c31aea0c3418592bb193e49cc0d393f700a93b7e08e918e9db3125ca054a0f941e2362689d3bf2936344a764d18311993abe03d88d2941f23245078f189d47020c87b4d2189a228025dccbb912e9341e43d88f299cb23fc770868915ae527263bc8dd1db2242a5c2ceaf087d062e0c595ad01592c0656b8bd895e3061446b4a79814211940784a0f89aa2332456c9752a32481c5eb47c7960224723b0c5eb00a9042e08580548d6b10ac4569226813b050c25d809d0d691d7608e8b60858318cc87340bb8a1e02ec87342578b6a0d5426183ca80f7118c159807b036e25444a2893712c61f1c3ae896f04ae245424b84d5058251b467290b88583095c48a82b300f617a212bc75d0ec20acc03d81b712c6092ca6f825705811d763b0807b128a0acc0db8951081e258c36b8ec921122c143ae89148f8f1d8415989630c8200d448a86d71d911d863b08fc12abe0a9c3e3476180f6251449b8761122a112c15989630c8206dc4a8896d09423b942078a0f0afa2bc44ad4a0f8ec21f1e1598963126e01ec4a281b712a225b4772891511d61f1c48082ad04fa00a42258641081e300415989630c8201ec0db8951128a020c8ba8d2101e91f1e13e84a11d411d86159807b036e25444a2896d0942103c49b844b0bd251b453c895a8bd3030c15380292a3e04f4998425792de00d44a88d0709aa23ac2f4827718ed01ee12b89150566258c3208edf120201ec4a8801729be25bc13a88b10ec22e144b647618f8e01ee03d8edf1202095c48a82750ec20acc80a8fc11baa038c5078dd912da3b9424a8f032bd101ee3b0833f1dbe2404232807b12de3a8c2be908912b61b5ca40896c9d4701ec4b787611dbe240412b82b31d46160a781c9630c823b8a751c9151e0625b436b8ea29e07258c13a864105aa126c67888311dc740543af8d6c9d4719bc7158926993319048c0958680f71d8476f8257056619ac35290150162135403d476188ca32644b6956312a23b7c4808257122a3b8c475827705661d8432d8a0f92c6245432086d712de19ac26a8a0e8ec332644b68ee31dbe240412b891508ca0acc4b18ea30ec2275473983611a12038c2214ea3922a258c32089271d3619cc90286d71c563a8a696c0831419326633e8ee51dbe240412b89151a5a326450680831a1134b677188eb1dbe240412b8915116234b44b74ee388ca10b42188083092a3b8c66f896c9dc719f47718ee592da199c8e6801712a13b8e76f890104ae283448a4edf88ca028c2188e8501460ab4232833f0cb644ac51b83c51dbe0924168869712da53ac70c895a9dbf06340e790bf00893a1601494c884af3a1476582a708ca0acc0618f0513162a141f7837104ae4a0482a80291869095e7428465150a3b2c78282a70cba41543708c3504ae00a2742c2b31bf939ee05194269bfb030c80a4db784ee3c2267ec277036532ce2079067221d2ffe16a8bfe9933005c24d8950988f09f47504b8599323a6a558c667147b126c5f04a0f92de2454a6f8c7722d5181606182a7042e00a4302499d96d2256a302c26b01ee03d430280a1030d204e13a8a0e882b005455889508583240440989268567118c06e89150582005c4a884150aee0acc475899d12da09f424d8927002e2544333867716723a844804a238cee) (ReplayFast.packedGroup 6 0x242499b8a9f06592e565ca88df0b9e13640008d0f23661ff44638a2d23a62e8e06e8908972b1a942fa8001160715dc6ab4a9b8826125c82894b8947b136cace499b908236ba279d051125505de8ba883c800300040db8921123e125c279892702ee247400081b7133628f45fd85e988c617a251ec91f0896248420788c717fa2bec3e688df0dea1c4c39bca9b083913ce00081b71242247c028892b09424d844cd857902ee2474492844b09e654f436d892d0c7a135485387a914721bd451687cb10621ac469b850689e72474000891f089606dc490805112564d844cd857902ee23d466b8089118e0e561538fc082ef000448f81b71242103c49289090c82125c0bb8395124e0144aa5892a872b24240bb891d000206dc2fa83950e262fec5ca4395924a000448f81b71242247451e892d0bea05dc47a84970f5e28e437a8d590f9620c45fe8c811a92231c268892b17f6321c2e18d0e82ef2474000891f089606dc4908497124a2424320840f133622645d1892d0e6e249c2018b0317f6237c014827d08c62e1c36b892b26c213cc67b84d7132a05dc37a83949a6f0c748874177883a020c0bb44f38896125c64087cd0f961bd4536879f09e505de15692ef01ea05dc05890e096071cdc4938001123e06dc49084971336009ca958f728e6f2e8c496891d0002247c0db8921124a2424320840f133601442bc86db2bbe4d8458188df1cce231c00e930f0e6d2e8e48e8001123e112c48481b71242249426a8a3d163a249c41f86f5214d28f624b863d1d6a54ba000ca3d13362e8c000857901a3117c56d4001947a0a844cd800108be3382000c927000224ac0688029123a237c490849b1d4e231c3e38afa800328f4068899b00a2005469b892d0dae19bca9e800127892e8e0688029147a237c4cd88f50512466c49381ff08be35fc00b8921174624ac36b8ecb229a4bf25d1c4f5110620dc3798ba3065e05dc61a4d7f81a2237c8cd892703fe23d41448925147a24b42e58d7f1a1e24ac370880909ea3b2c3798ba2a337117c4cd8579147a4ed40688a3d13363bcc8a6c353223750ac80a4a3d923a28f448480d1172b249446f89270b8a1f8a51ec99b0af250dc06888df121209f499b892d00a24d844928641229a441a068c99b0afa446c66f845f12560344493886b019a24b2068cb95055623d466f892b09ea4d8488d82af118e09cc49280d1002e28f449040d19212190449693370b9603443574b95972a266a88dc99b08be51b259bcb371a4e445e28890faa223331c5fe4c698db6446a4cdd117222231a44cd86db231f15fc6ea499ba22e444400b89211246249c5fd88c713361b5c495822d093645ae41a8d1f138b2ff448e499ba22e31a44918cdf08be266c4e2865aa22f237c8888017124231a488b80510db624ac9b0849b22d611947658b051212311c47a516ba222005c490911700a224ac24d8c69123a237c46387c7052a061400e845f22d6134428387cd0e4e037c07080b10106462e80a8430a2d7280417780b110b620c288bc927222e24928b2c5831ba9455e19f92fca2ab0a948bc40cd88be014453580cca29b1fb44ea8da9108209543bd8e7c819b38cc44380cca22331a422f8923222201444958925125a18f45c4859b229a416c19f9156a29b166c31e84951376409c41884d118d62ab48175111924a53644959051124e249449684d50cd6361a634cc69124a06dc888891ea22f1714a964c69836e248448f8923123a31a44939117092e247c207859516a1445e225891c98d3247448f8923222e112422988c700a224ac36d865b04e60ab447a84f518d1445e0db8921123e014449584a1123a103c2cd8b50a22324842078923125a18f475a8c251239414600a89209b3f119432e4bfb9b3e2fec36b908a9b3f367c490892b093641444188c8ea0a3367c490892b0936156c37a8d71124637bc4cd88f50a32247419f8bad140a247a6b8c57d2abd2fee492892d1b3e24840288bfb107e31ac6b889269b3f0abc00b81b708ca00548bc4d7f802a34de4908925124e172c8288bfb9d6a135431e94b09337249c28b892b26c237bc6bf899a90cb247447a9361125626644188a95182224a441a8d1f0f221d7c16a85170aee44446e589270806367c2e18563158a0d844848bfb04ea34dc316892d118e005c432801a9b9724744188a95182224a437a851710b2248424d9117175a1f1c6e5891ea22f20c454a8c11125215dc41a8d1f0dea126c5d6891f0c5a231c0c2850709aa50dc4965111923a20c454a8c11125220dc37988351a3e1bd449588f505aa145c31788591242126c5d6891f0c5a231c3e38027030a394c5fe83790a0e249c17a9117266d436e28789230b36408446f906f11ea13dc8e28928a047103c08e9022a1871a949c64cf789b2134c67b892ca1830f7c69450bd988a34a285cd515048d13ce2078497083a199c342812b08361a041d888990dfa1cbc23b80ff02962df428389270f9642e42798928a17313d4853c40f092e106c028892b0cce13dc492891d068a248c2bc8f3b118e061428387cd0f961f246358a6d0f3e28b43408475180e163449686db2a7a36344845089939630424cbd193132e1bf47be90d913f1418699989b8a097134421e943f0d59411e26d91270a0d411626d90c2a06304ac211502399d6408692880172719))) (q (ReplayFast.packedGroup 6 0x170c59484571a923c4caff929715c6397c6b1881925e628b452a89f90ac22e926a4c0cb02320db452a8d4925e53c4e594867d1d6a550c22b8e790bb63a2c78f80cb0cca170c54b828d09361924979881914aa28b41b6856113f204645d24eb59cf23c7c06580dd19ee2714aff8001042e0c0c13885610886460c22f8b949c933c7c6f7c0710ad1372e08782c49aff18c489e4d4988ae358a69bc4e709c600122f9c61d1c9217ca687c59b12b11f162b986db228e176c9118a750c360c341f287c499ef0a840554cc58e66055a029c08900a5310600c8000986f0db4a1540bd888610fc06080bd1f152ffe1b6811897f7166c7b34ba3821241d46ba4ba1867e4c6a5cac59b12812ca62cd893295c72b8c5ca88ef052e09f41449543266a2ca44824b9595c6552414b827d0512550c99a95ff165300a409e4ae395c6552414a89c495c723bc14a88d6938b166c4674865a34a559c0d247d1945e29623e3c83110562a54516864916521ac23c7c9a102d2002238dcc8f234a0bba389c5050a0e0eb45d0414b829603fa313c571037d17c62eb8a1e8bdf13642ea949289bf137c17d86b089e7170c6c644cf823a192406cd175103501ce8c4864680b3022466b40018002016448480dd01b201cc1f4d495033501ce03980d9017e0164000890901ba17ba06cc0bf124e133c496891d00e6247c000805912120374463845309e6150444c86bd11be0fa449580151242135406c8fbf19010fa605f83e90c4e24744938403099e24b427985f08d7b0a9462043e9923a02fc4938403099e24b427983e912564d842f8c5c7186d133e48e8059121202fc49384f30002133c49580dd118e2ff484987ca899f016448480010dae19bc8a384cf0e360c3486f44cf958200021f4c0bf124e2474039891f09e6005449084d50fa2320202cc00107d2247405f89270ade248c039891f00b224b400b89210b2a2ada02cc2f90c7e02fc00083e90aee01621f4c3e91256133c46380bf124e13cc8b58c8e87d301cc26788c7000202fc49384f3123a2ff43e687cf0dea0fa400b86d70e26101c94688de87d302fc49388c709e624745fe87c9145a092c496933707d1133e2678f3b11e9133e2f8892b0002118c32b86d7125a18fc12593371ea202fc26745f18cfa4d8435e40bf80a224ac00080bf09ee23d205fc0bf118e17c4028936112561af62798bfe8be32e8c000414d995e35a205fc051125601cc48f800109ee49c2039c4f3113202fc47a85f1118e1e3c46f886500a224ac27a81851a9220c441a88370e4e347c3798e5300e611242868507123a0ff4959814c80e71e3c46f85f1118e02fc47a800110ca014449584f509e6352441b86f31ca620d468f88310e4e061435e856f113221ac49682fb123a1f1c00d8f7907fa01ca432c9270be21e3c46f88c709e64cf448e478f8d7a083400086bd0ade17c446380bf11ea13cc49584f51a9220dc3798e530f1e249c22f8ad510d64cda3c7c92b09e602fc47a8d49106a347c2f889c5118d1af605f878f12561af447a84f300023524495892310ca372c6f7478f99be1af646f89230d7a1f8441b878f00a23474493478f817e23d42798d4912551af605f88f50be2231c1458a530d7a24ac27a82228d7b1d1c2f888c700a2249c8b0891c8d1f117c87445f180020374000862d11be02fc47a890904ee13cc2f8892b26c2542a2f8c91d000218b446f846500a2249c2f8892d0dae28546f089228be3014448480010c5a18fc17c8058817f000405f862d1d0902fe05f82ab04e600042f8892700a213dc49545f1918e237c279891d003a43ac5fe40bf94ca000405f88df0907117c85140bf800224740558927118e13cc05f86d7125607fc378845f14c637ba05fc0bf000202ac493892d12124cdc78940bf89e6000415080ab124e120c19f86bd08522e545558a630cc2248c05f8bdd0d1e2d5449540bf80020a8424186bd0852298c49180ab2146237c5ca862f15b602fc463833f123a249c10884f30be207a40cc89210f8e2b8c2018f35125a1e3c9368aa116d224aa2f8c4830d7a10a400082a10be12b8e463891d0f8e100c26a8f3515c63c5a35ec001054202fc01388c7090602ac10884f304864ee40f386bd08922fec2bb929f1e3a2d0a5fdc91d124e100c19f88df1e6a2c5c3e78bfc8d7b0a849dc82110486079c2f8d0a314c6065a05fc2a10c5a1194051802901ea42fc66280bf030d120e22f843121f60004555842d15b610c45ca868d0c5e2a142f88559067a120c1dd84cc8be318bc5558adb054202ac10882690d7a0db4a32902f0be215aa5cac211153718d451ec51321f51406602827089e72a6c48f845f0a022424279892700a224ac24d8921002e24b454d891f0002442c47a8495113210bc0418f208a0313cc49380511256126c4908001221615cc54d891f092a117c6ec905b01ba3eec27393a71e3e4ecc81a44f3947a24b45ca8501095e12642794b95896212742794a3d9536247c24a80171242126c495866f0dae1a6c7cb869e8a03140448e47d5ab621dd2280ca9b123e000428087d50c5a171c68747d59536247c5ca86a50bea000446387c71606100c44c88df10121f5451e48098e8e4582280ca9b123e2e542018899100e202468f86f30a0228f651e89b88a031a9454d891f00021f1c280862d11be00a406e94c903fe) (q (ReplayFast.packedGroup 6 0x20644ea8a2d0b36207c44b8c07115240b2177c67d01ea550c2a993f3103228b417792f3002e2e6474542ef8cfa03d4aa1862b0502506416a95ff27e6206c53682ef0426103c5ca89f505aa57fc168867d01ea550c9f988210e860a042a9905305521044aa449f58cfa03d4aa1811d27e618ac140941905ae208c68f88191352167c4e2845d030a141c8c884d109a61bf422080b11c89182e54c868481eb018433e80f50aa639e42cd93551d16062e05f813d8db6542433b909b031503d603089f501ea04f47828255a026262a09ec9c513ea04f4aff867d04aa4bcc4408e790936061422c8b5b000220d468f850709a21354745860b10d527d633e825525e6220473c844908be118c5ca89c51c42103c0c280592bfe0844150804f0a0e134426a8e8b0db6577ca9e954915c6182c7ce8f4681eb39e44fa8a6b1e0a0a9c061802901ee03d40b38fc293eb04f4aff867d04aa4bcc4408061138a4bf45ca80890942114c669413d8cfa09549798e79155638cc36d954915c600a4745813d09aa126c4e2818508b244e212ac0611cf219f40db845f13ea2c3482d84312a922b8c24a808304aa2a248dd89c5030a116400e80e10e4e1f34283800109a219e4376902f067243ea544c0611cf22c3422f92fd0c0b18140004a7b88be0a9c15092fc948b117c32e8adb054e4bf212ac2550cfa005c7458a450aa527d633e80171d16154c12a89f5148b45a444b49f580c206dc80a80010cf21bb419a942a84ab20fc12a872700c206dc22f80170cfa4554aa48ae313ea37f480a89c508b23ad24fac67d002e01840db845f107e09548aa8ae32a9220f453687271102416c218849501062d6caff91bb138a061422c8b2e84ab01840db80171cf2029c33e80171d1645a499a8c6b0ebe154c31e8061036e117c5718e73148a0952053c57f158e29ac053485988ae191484b8552909f13b46b247c5980e27d444b46c5840a19122a9c0611a1d0fd624a941882d7190453d899280c319f403093351cf20fd42ed8e8b0c7e170c0b5954311020be4357855321e657fa2a9c67d1cf205ac27b954287eb19f40b595431102018499a8e790aa63a2c1fa92f309362c7441e8a6d16b61b121face790cfa05acaa1857307ea01843e2845f0cba216427b82b08f8b19f40b5954307ea39e42a98e8b00c245a499a863f0ae622046cf82ad2bfe43cc0008b1d0d624bcc26887f9205e19e408a876287eb19f40b595431cf2018499a85531d162e5410c8c4107ea4bcca09882a8e37119455746c589ee57fa2acc2b11d99154e73c867d02d6550c2b985930db6186c05f83cf8db619dc0e183e529050996100832c82d719f40309335050204742cf82651cb6206451683cf1d1619948b48e2902d50f3e33e80171626018499a82651cb6206c53692f309361a1416b859f079e134c26b8bfa879f147433e801716260994979849b152e57fc1098061266a396c40d8a6d0d0a0b5c16886771046347c3cf85050a0e05f42cf82cd17f603ec1e78478887b176c4e9430d8ff2086a132c457165105ae8cc8a8f17f501865d28b291cf2164c33e826506da0464030816b1d16005c979849b061a550c22b843d0daa42dc31782ef172220c45718d82887b092c7d08b9e861b1f1436d86c50da505ae132836d023201840b580cb04e20684aa485590abe09ac02d866306de0d845d28b291cf219f418680dd19ee2714aff8c57030a1164329800100c6110497984d10936332a186c119019609ac1398e790b2619f4aa18e5f103620845368743162e0c344e281092bfe0b545e2810f153a020433c809725e6443c5ca430d88ba00740da884f071105ae030826506da04646028c3704e10186132836f0cfa0bd421e8061061a0c0c745866502d6156438d416b84ca19f41b7843d00c20c341818ba51cf205ac0d08c57017e1b7a0b5c2650cfa0dbc21e8061061a3a2c332816b060605cc06582f506da04645d2826d0aca09cc317876325e613542a9443d84ca0bd41b68119174a39e42c9867d03460c2c18081f11d16199421e871b186e187413694970dbd1c6e73c867d0aea1c6c2b995428e3719f45718ba5023a397c40d8819104a46645368a2d0de61c6c547867f076630cc5fd443d84ca19f41858e8b0cca0c040d182f506da0464268843d04da09cc2a9cb291cf219f42a980bf2a85154e08e8457151109965d28e790cfa3c345718ef705ea373c78984470886112413285530ad215ccaa1811d0c8e20645168d490602436a6a4c4d10cfa018469b84ed16261ac4745455384ca164c73c8ba51dee3c4c22184471b9e19f40d1855300e2327c1f2861b0dbe037467b845f138a57fc8c18b9484cb39e45d28ef71e26111c6e782f50cfa3c3457182650ad63e942b99485193e550c9798d491d153c4ea1582670a2615aa77bce79174a3c3459485930cfa3bdcaa180dd0ae627143fc85630ad2116408c942b0c5e3b3c86d81a30886459c329861c9def19f473c8ba51e1a2b8caa48b290496115c77b86471d16206c411801714da1cac9798eb50936111c42482ef042e2e7a786c575034215a277bcb2908ae0474331867d2a922b8c72f881910462a54516872b1a3e3ad422384d114a21ab477b86b105f617545fd4eb58162030c78689c49a931f4472f4849834621247d24ba58cfa39e42ed8e8b1d6a550c78f80cb0cca) (ReplayFast.packedGroup 6 0x10ba35dc45f0882388c1a98355202a4b9c50a8e27085e01e45c086bb0dc1389e2b784cd0dc200fcae7884f0d7e14e4a9d81949c47117c2168a85099a010c1e492e710b901d603a8353285643941aa89a100fa125433e84cd0dc205147118e89124d388e59488811702389c75a924711ee388c3e74eb596b620cc6ac880d059a2472713c8d111fe24d422c8403030a165c7f14a81848a064c540843104860d4ca8a4245848a389c12445cf8cf218d226ec66b0b9e1374a494e798cc63c62732c21b1305205e108881694e329c43224e298cca0b441fa4e278c665024a8a4d8393fa0b9c26289fd14ee064c6c182470c6654546d4c3530a79360e4fe8193098a29dc2158d649abb19cc71582131aba27f425d869303264f4c1238d65a22e14f26aec2130ce638ac65385ab14ee16d437180a527ea529c9364cfb91ba42ec4854c31808616d46184c2b8cee514a561d44f08c62854531850f088213bc35f86bb1ad22e046578079272120268ba88f889e72e042b6883b0435054632d890302a2202427989050cb6240c0a888ff11e62a7c337909d0b8623d436786d91ab51b3e36686cf060e213a404c907276e3592279c65b1206054447f88f311862a7c9ac882113aa13cc47d80171d1a241a279c9031b52240c41089d5103226a447a811d049e0bd443d867709e61b520a8c8f311b62b0c6ae88f51186196c4818151101224146c18da91042356440d8a6d0cee0bf446d8cfb13a600140d28c2a99f7170c2ed8cfa985717941b7856b0a1e30ac47e4da989a24a4a67dc90103fe3402404c65b1206236c67d93df264620944618901101223da67dcac311b633ec4798d5da09e241a67dc66f0bb61b64560948311e92b0e32d89031b5220946c141518cb6240c47d8017120e359468388c31586112448188fb002e241c2a0811d11e62a7c46d88911c7a175447b801d1a62208440c8823104a2c5c516872b0de61ac40a890d90dd21e2c0c28ff101c20ca41fe9306958723ec32d890311b623cc54f80171a0e230c47b88fb002e241c08e801d1a62117440c8823145a1cac71e86b109a2568c220465b856223cc54f88db1586196c4838d5d19f623ec7c782b11fe634be22f8c4099f70ac456188f311b62a7c32d8fa9120d196e46188f7003a005c93f88fb120207fc32d845f11f2125c87592468cb749fc480801711f6298c32d88fd0dae24142d0849b0de12b0e47b88c311b623cc67d88f908a62b0c0db88fb0562061424b8afb120201442bc89050cb21b6c483806f16392b0e67d88f911b623cc4618a9f11fa2b0c47b4cfb91e6236c54f82b119f623fc320845f25fa405432e865b0162160c30886db0332241c68388fb1a5e2c7267dc8ff0c82230c47b801d08be4bf453390150af202c44808af319f61cf26b2c6a51a0e35944fc883f152a360e9f988f29acb1a9471e4d5d8d4a341c479863f110235941b08d5d11fe456440f4d5d9102230c3528d0711b623cc31f8d5d120223dc357928d108135963528d0711e618fc4408d6511fe35be5ce86ae974b1a945d24d6591021a9468388db11e618fc6ae89011c9e23f42b794729abb0ac446188f30d4a341c31f80511fe62414224845f030a1abc47c84ab00dd35264a88eaf20922402690c6411e59343e288942a99a725d44b08bb712dd30ce8f194ed06b210c20ebc19d250a07c40eb818d008a0d3ca154b099612271441e4c2f86da43ea5fdc97512322ee431f93c2978b198c17c8c8d13312e9647f88f3153e35ba5cfc8ff11e62a7c6d34b9585ea0b125c5c59722452d9e0fc9446965319dc0004ae386623bca4c6c577158921664888605118a01844c6827310b20ac446e818509ee244c571890a961b271454c4ae3803a11645b687250f96037c0588a991236005c487849b1a42141a54cc83d0fca2d3a544c5e113eb399436849c5954229b428c8681067e2e2a42cc98d1222220403082ab10b126360308911110241bc4c680ab11e52636489845f0cb61b6c859891a8ef71c9c68f80df0ef6141a302c605122222040308a6b1d0a216683788f28c0b1194153865d0afe18122a9c93320de23da28ec6791e4d104617d8e2680c32ca433e80f52a86115c030867d1d1603d4aa185530c8a2064516841105f6225a208c5530cfa03d4aa180610cca3a2c08e882113aa17c440d8a6d0b3e4da45fd40618cfa005c589806101ea550c22b8b6685df0f148a840618cfa03d4aa1859f0c5601842248645103629b41778e8b002e4bcc2078b9508c2271424d888509a61a1426b82d717f50bbe33e80f510b2550a12ac2fb1865018633e82ef00c209544c68e8a84ab19f407a9543266a4fcc40c8a2d1732154a030c2ef1aba1474030867d01ea550c12a8647103228b441089d505de1254315811d0aa627d474585f115124bcc33c95f509a21042544c62b023a167c253846b0d620bec5fd49f58cfa263600b849b25e5104633e80f52a86191c2a9811d185d0bbe315867d01ea550c08e855305de4cd420892f3081e2e5412a86472832208416882d513aa1474aff82170b3627144fa84d1131a10fa4fac67d01ea2214aa1459b853e414a12ac67d01ea550c0308299051a2714aff8f0504aa2812208c67d01ea550c208941905320a344e291bb2bfd104633e80171d1603d4aa185530b3e0b5c16a95ff2376271414c8d311042))))) (q (q (q (ReplayFast.packedGroup 6 0x323c41888350dea347c20d841d1b3a14341bf80831a4e3c0c475477ba16e0c1421c8a7e8bb301d420a896f1102170c280896d002e254424d89270cee176417a86d509a21dec3e58a6d0f3e2f0c4ad87fb128a1a0420792a08ff7084c33b8a6708be18d4a3c89908ef73abc0c286cf8a0e116449b45d99d5e10544b7801712a2170c03a8501122a249c109867704fe0614367832905a217642078635128a299c4c882ab26b61dea2ecc41512de3abc0c288810b8614044b6891504fe1b3c19482d7002e254424d88b116b2134c26b8d29009a1bf43fd859f1a4217625acceaf082a25bc00b89511102170c03a850112da126c48a8927042619dc31a8b590c8224dc4b184590a1e4d6c70182ab0ef52d6639c8f2d0f724a824c8c45f222e10c429682468f5b084c4c146cf9d5e10544b785c30a0225b400b89510936249c1098677122a09fc3ba87730ebe29b45e1895b1cc62e044b145018dae19bc3678926882b1a942e3841512da01d4a3580151f861404708840f0b861fe449380a90ce6086c7c78b811f5114062e3841512da1a9403a850100f6299c6ab8ced056114062e3946b00ea170c493850106020c0c00289910cba09741b785688a03171c20a896d00ea51ac3d689270ce6170c10b87f908be50ac54e8501088526be5a584769323117c3d6c5c7082a25b467686a51f1e171c20a896d002a3f0c708840f135e3aba20ac4151c22171c75786a50f5a3e3c04480351102000400c8fc3081e39342298c008f5b105470885c71d5e51ac03a88810f5a24544c8850f000200647e1840f094239342298e81163926463528e39082a384472683450cfa4d6c4c885188f5b51ac352807515b652543d6441588be01d4352867d19810d9e17d8179189d01d65ac946b0aee171c4758eaf052a393400e86a5006a31cc20a8075002a3f0c44084d508b206147dd94c3107e210c3938d1f01c20d9c2834efd8f9a20fc77e4fbb96b2171ca358c73082a01d422f89271c8e144c2a8942b088531ce5ac8075002a3f0c2078e1128d63934352856f1c7215dc2e38eaf11d6007422f8fbb18e63e3a77ec4d508b21aec9548efc9f87171c4a84415882a2d6435285c7006910565ac8e110d4a51ac2b78e3900ea22042e38eaf126e114c1a284149f7733b403a4fa980f6415a6cec4971b39148e291893696b301d42e18b591dab1b5c3378ec78d9e00020c0c6d70cde00540c04d8188ca04ec04b80f09a5b25642e2895a833315dc0cc4ced815200025acc96f214215bc71c8577165906666f088f080eb01d42b78b591daa01d42b78b59002e38e4a778b690b8e01d42b78b59002e53bc2dc819926b6272441989bb092a416ca174cc5893626ec26a920910692d6603a856f26b615dc440877b16b231de66288ef11ca238447388db093637ec7b88b55106620d4471833f1ab2347c5fe88c101ba34246968c76998b2ef46628ce58aa6126c6f0894c977b07fc5de8cc592be378449d4bbd8aa62c065808b7c8ef73abc4b6893711d6256c4a88295030a007422c8ab71bf6126c4a288310ef620d25acc0750ade15dc3b2c02911021d9447788e511c2239c24d8f71045a238c41a94c91a3e2ff44604765a6b600a4440876512aa257c49d8ab7080626944a4880129922b4c8b088d68ecb087c01487651c42126c25884af095653244528931119a100c4d28295030a007422c88010e4e3b1c048476583fe1d945ac86f112624b5c4994b59919e2334464822d08062b5c4d2476583fe00a4a648b59106220cc2ad8d5917b204965b4893280eb2204a358fa500ea148c5de857d0052428400b84030b8a23a44a785970b92126c0ff86f119ca04944688465055a431ca624125929e126c2cb92d912862d642258831106a1d9437a8d1f068243dc640850d09ae04947884bbd80ea3e9460f85c5110225647f0894e8a4b17144a78dfb09364442291c5c5126901d67d2946b0b8622044b7807500023abc49b8459002e254424d8305216e085c33b8bdf09a219440c285070f9618d44278a6d28922d6c2c18523120101d6757893728d625bc22c8fa5002e254424d896300f622c42e18881122a190413f8d81035a00742c180010cee1b3c327807515be14942078bbd0b3e163439c87030f723312292c641093633b456f407580ea2ce488b85250861360600b895109362204475857d26b636044ad4fa592ce17144b64ed59daa005c00a85b903323104890842c9dab005c71c8495002e25bc00a897511023982697c115059d30e6a8c8966862b15bc18a47ad9a5e0352093c56f1da903567a380d512a22df406a893112ae25443d6883281ab3d1c22f8463089230e406a88d91f6a234a06ac44908be118c7a38c390cfa47447d2896f11d6251426a801d024e1bd456990f71a92020c40b82d1221e20d468f850701aa06ca093c7cd1062049c3424fa58892117c2318f47187219f48e88fa51f5220c49e386809f534b344784fa5880641cc6d14c398cfa4744832892f119230e43e687cb0dea29b482490f70d0a23dc766c0831d99049e82284d5024d3dce6a9893c9e8f117c6208e209e3b06dc8b78ef78dc2101a766c2d1102d0fa635e83e89953005c6544eb58b2a0a346524e278cd2171c8864e23903629b49b84d93823a364a23dc0fb08f51aee26f8d2921b2403203ac45f0cfa1aec03a8f6f26fe) (ReplayFast.packedGroup 6 0x40bc221817123c653a2141ca4311e2258446c891b0506117c49e801d08b20d845968b0120b610c426184b9010625d48e88957145625bc0c28c4701c2241c39484f7229128ae2018a2b04592c061b0893d11b2116419f83c5070e37643cb808316012cb61b0893d11b2116424a905b1bb20cfc04183870f2e2c06396943094872adc52184951ffe416a55bc45f205e110c0b88c32948706641b08a4305622ada579cdb70fc92ade22f8ff31ffe4bf2521c05112ea258427b8c591ce928fe1a990fa942f01440cc477b858e0c0c180800487bb00648e84199927a0f744b7819911e220cc6ac80752175066650b877b07ba20c42ad896f12c241e40cc4a17841a1dea3fdc2d50d16246a3bdc96f12ea165c1ee88331ab201d449e8bdb12dd1a461558e1887bb0f744a5869111b21fec50b893d12de23c403a877b1295285e2be8d568ff725bc1ee819912ea01d44b08e1712791a464b783dd033225d42cb8075127a2f6c400855b0d2234744b04691910201d44b783dd033225d42cb869111e21fec1568dc5120d1fee1ee894b08ca25bc0cc89751102338428089568d230f740cc8975129618b44b4896f0b2e220449e880d0ffe271462e89608333252c0cc86910ff6337c47847fb80ea25bc4b481ad08ca24f401487e312361e1e6fe8f07186a2a1482a4691929625bc03a88d919be1e1c4784199929625bc348893d0ade06644b0469180ea355c4b788f10d22060446c8787927a1dee85d8765882a201a348c96f123623c413e81ff127a573485d43dd8ef61d943c387fb12d2104c4b78075127a1a4410688f107ba1f8c48d47fb88261b744b780750ff6258449e820d142e23c499e88d8942f143c2098f511e76037444dc31518851fee68d893c8f0f25bc85a89748ecb25bc85a87648ef7104c3bd8787002a4e4a3c3c77b12c225bc2ca8957156e24f23bdc413110215bc2be8969036e41c49a083dd8dba24f4478896f0bd24cf41ee4765802e00544ba4557a5062df2291c597160114062cb8df8882b0a5400e818508b2100c3958a131a3e038479a8bfd01062f2213cc56306c2155a0c0c2a71b3d0496319851321f621ca03ac52304f2105403a85c30302299c0928fc10a0200543c3820d12ae252c49e88d911e2125c99e45018a4601d42e187f9030204948c286e11cca0002092c0750302299c4408fc10cb2140400b86d725064d6c09287df1392347c4198a42824b220403a818114ce3f0432c865d0a02005c36b935b04f2112494181251292232c4a0892f230e1f2c5fe412595862b2434088351a3e04947b88bfd119d14060c080750cba299c20a9393002a118c13c841500ea236471c877b0a011b3e66e80008a0301d40c08a67082a44ec9c941818ff6148c03a85c30eca06042878caf0ac906063b286cf0302005c3fd92830a0209e4440935b142e226c5618a3f0f571eac63c4ac394721bd43e5883114871a0455d4a3fabf2252446593952579285e94187df1392291c419868112aa241446b904912911d96367852300ea170c3b287f92a2a260c000476585561b3c00b81810eca09e23fdc6cf0a4601d42e187f91baa1fec31786330a1e264403b937f14021b0c16780009323117c6ec82ef0861228ea0a84308ff7117c367852300ea170c3fc85248d9f0604280807504f2105446c89750dc237549458b7d198e3dca0c0c50104e6148c13c841500ea170c0c082ab0f0e23643678b2d1c711e1e45f866f0dae321c7d79265158210dc6f7418180ea148c00a85c30f0e22fc33786d7190e3ebc31c845f147e2b0473481810a56228a3c3c5c300ea10542918501002a09cc13c890711b21b3c71c877b8b2a24f422c8de111e2355c4a590710112290a367c20d1db623c449e836108b2007420185578712285c57945018a4601d42e187f904f2105406e82af055a118c2808015117e24f44788de112c2143c76d856506de32bc2ab805b0349155e278944f1401140623182ad0a4610544408501120e330c66945018b86148c1578029055a01d43fc82790a0224ec4778de11586257a292cc2b0001140600082790b2e005c15682af0b86148c03a87f9110219dc10d850111ca2e046728bbc8a47105413c90a10b86148c76a8fa48a47148c2e282788a4714942ab8523055e01d47e0455780ea3cec6ad452384f2165c20a90a1002e1b3c4408b5b106635642ab85228a4b09e42e288d10b2e09e420a90a1002e149429146cf893617144a745d985a25782280c8810bb2126c5ad88310dea156c28085c300ea1fe43678edb0ef6213c390902f0f0e232a3bdc21b106a347c415877d0cee0bf418384d1059e03ec4d090090886112422f901e8d9f170c4e988810936140433b801704f20dbc00282fd086e1b3c287935b0ef63d4463b477b9cc2233a367c0750b861fe4a2945d98a02126c13c80750b8622046ad88c3235a1fe47a8821b11b6260c5de4501893609e4067850120e6491a280c2790cee126c5be8835106e347c379828b0b860b540c28c4f065e0bd42fc86d509a2142213cc4150b862204757896f002e2544280896d093617644808279030a2d6c41a8d1f000242dc26886ce84f3220420a896f0bb2170c280896d1202005c4a8849b1d5e245413c8ea08bb301d42ec8adb08920a84757841512de06142e1850112da005c4a8849b14ce251449b840f0ef6)) (q (ReplayFast.packedGroup 6 0x201433ad227097a19d24c6c017033114be00b89730a1e02ac24a897503ba15b4ae5922712962a4440d8a6d046614dc4bb883b167d08ce00b8232888b267c32342338b264d1434041e98afa06fa05dc06314ee14fa055c0170156241c05d8273046607a44b981990b76477c28791850c0e263413a891a8467005c0558907017608ccadd818f244e310414689728467005c0558907017609cc28781e912e638640db8465051623620f4c017015652b205dc0bf11e20a444b940ab84e6005c055852f032606444de80bf11e207744b98285053631bc0f48445123623640198233078a14dc31780ba8a5f18ec12480332b7502ae13980170a5e25cc05f8691084e02ac0db452f8286005c321852f0326064402288f107920f140ee829b18de236462285368a5f190c0a18273002e14bc12086332b7616ec0ee452f802e00ccadd8511012a13ce14c88d8888b09cc00b81e9218a00cc8ff863b2b7507a61398243049208440c8891b050a23c20c3cdbb0482091c1398083088a1922031c06309765562031c52f137a16dc00b84bb129619c4add95fd139a079c05f88f1120e25cc148892d089a1924031881b123628e40c381e9059a13cc1624187802e25cc25d852f2ab257f44788291125a005c25d894b092a0cfc4b9844d0846022446c8083030e18cc2888c46830f26f4171801712e6087c29785b70ce256ecafe806311e2246c0c38d47059a13ce17a821b05da0cc48ee8968830f005c25d833f129625cc226849500c614bcafe88f10c9220644d4842301122364041821f098219c4089893d25c625bc2798187190d07a608a8353002e006463993c703d225d2639c115002e56ec0868351008a064c483818f18e5321e07780b1258531ce08a8353002e00644b988f10522252c49e84510c9220844ea867900c613cc48d89690b1f163c6c64c59802e4d1400c81dd18b2241c4ba928b14da1a042c98e8b003231bc00b86df0cf231cc2888c77822a0b32639caef2b9637fc5a0918c98df15b40df4c59802e25d400c89732516252c2268a96989f0fec2698504988f0454a2780808c07289c3014c018a6e2c642df49ad982224f20eec1dd12790e1e16a941883bb30044ba93c712e6115c600896f0c8a206c536897503ba475448341dd988e25844b98457180225bc32288211ab2077440d8a6d12ea37ec4ab8627125a084c0c883871af226b4622c51101290e1e623896112e6115c600896f0c8a20846ac81dd0322206c53689751bf6255c3138bd903fa208c68f8819135222f401388d903be06147b9829d070e12c4257891b188a26e40ad815d1dbd311e4b98457180225bc6f98974986f360c0518432986b1a8c80c80a514ed30ce26b8ed8980324b40f4c6e30ce625cc08e81e912c2569471587a71962252c83894ad16ca2a420f4c67312de145c75a890704260b84970869d0d3e0f2402281e924264334ab2888b059a09cca1e82f50c8e3d3ca99882518020aa43798eee980319cc1688ca9129612ec34f4bc9a3a2517c3428974977b025c21847c58b3e1f125bec1190c692d661ba85a125e226ea596d04315da1354a4d8375129d2c068e88019268d2bb626a8950946b48ec1634103a226040a055c0ab03310f76a2f8be082e30f7473740e381462a0205fc029017e118c0b8894b01c61e1e06e878681c7038c21aca1712e90a0e13b8db719fd038e49680e30cfa246c01480bf02e2252ca64890708c60a0c2b7850f1d3e27c4440914528be376c6d88a0d09e2020c0b380f085070b5433e89611f46363a071c029017e05c44a594c9120e23c448d8463127a4db407189611b6e1cfc3f28cfd1cea0b541bb8a3481c700a405f817112965324478890704ee220414184951c7e416c6ec80e320290a0e5068b5b010620c47718d0882e302fc4788413142e25d494581710bd2246c000801923a2311c4838b8718de3cea0b8c413142e4df205fc17111b2066414188f1052a06144a5893d003a116405f8725148603840588089120e33dca89428382e20664028928b12ea23644a5893d123651c410c8969036e4db483891d1050644543e587e500360dcc739428388b2543205fc05112ea252c51c8a6d2306241c05f801912ae443c76690f682e323c449e88d9003a116422f81710506110c81780b109a2061414a8a430e4a1c9c5508aa50f9a0e1c02889750a0e125482d8dd9010610d42bc8adb1f9510d619f8e82870f2bb44b7428391e224f446c801d08b20d84141833f086a405405883870f2e1cb4521c185052a037a21ac17105060cc408c833f06c2117c478893d11b2007422c836f0332014467b8573120e30dc0c2843512c2340c1c34435888213444ba850f170239a4330827103464e9ca2f8cca85070a0c0cc845f0862020c82d849502e223c449e88d9003a11640288cf712ea4d143778907030a038493a8b5a8507117c218808302e223c449e88d9003a1164522828312c2160c0288975030a0a548d34283948a15e40cc417188be0a0c521817108622a1497e9117033215e4ae14171948605c421a8e2d1bb1290e141845f033228ae53180c7056110d6141835506a6117c871819900a24f8432e82b1018e10d480a9377008a3d6c49641718506066422f8443205e05c48f1843106aa3764a76807d00a24f8432e82b1125a10d486286b526ed0a0e22f8a430506) (q (ReplayFast.packedGroup 6 0x425441086448333019c03581990a1506d6608834503d106c62ff81b1035a0a1445c80511162227413b88a1036e229414188bd0dae112c24b933d232222243e685e9170e2b4c44a81b511210a0e14288b900a222c40d88277036e22940238049005600b4788863d0b9619ac7fb87fd145a44fa13bc89d050a22e402888b1035a01a403582831d0a222420a880704ed0a0e448828311120a3c36e4283835a00a40238049005600b40d88f11050a22e403484650f0e22544eb8283117a22a433786d71c5622623c3c4650f0d1b7644e81b100ca019c444845908be4bf440b90150f2e02c4a19405380ca019c450840f092e113c029429189aa53e2142c2910f221e5444882851162011c024802b005a06c4788867d035a01940358805117a18f433185cb1fee1ff44038a2d1a3e227436e86ad1b460e2426888a506c240bc0db48058f2a224414288b10cfa06b4034806b0d4a4f6c24d86dd23221f3c6ac82768dbb227401486dc85230a14458806900d60a423cac285116201a40358291035a2b4c0da8895100a17a40d8828511622b4c0da8895100a1e5444e80691bfa10b424a8522900b06c43ca87910e4e227410f8067111220144508459102f455c80748058112114c59847958e4e0194033844908c6117c44488a1051e4fea297c2d52a4d0a46400827780ea18020dac06900ca09dc0da404f881e013a142c291112214bc142473f85ea0422297c27d112a0a544448273036206b467a4285852222440238049005600b40d88f11035a0a14a93943905a20bd444c852f112a0be409e88bc8a5f084c40b83ff14fe069c8ae937f00be1dec1628679026a0022148c2d50512549c142c77515a63d2a0d8c2850522224439f88b5036201443ca41b18e7e22d403a88b1052206c43188633035a06f4454856f11321bb4297821a8f2b22e416a90812a4d1cfe1428794852306c41098898850b06c41428891042209f444a428583620a144e688b4850b0a441428891042222520d8c1b10bff267c45a41b1805a011c024802b03623d9c402806900d63d2c39f8ad3154220045b488b900a222c403a85950bfd2016024802d0056011c0d88f6700d201ac4028573116201d42ca8e130bfd2016139802d008e012401581b11ece196432e8449100a1cfc3a28aa11a3e3b145b488b9002a1b5c45284d5117906c60348065133e22d450d88b100ea06c250dc99f116a2b8c50d80c71122143c5418f4a95c7031c1448890950722f402888b90e7e29b444c85cf114a126c82c4a1b80a222e42b7806900ca019c03586a524fe21ac9ed82730892126c8d8850c836306c4aa68ff6942f02c404049cd84ee0a3c44a80dd111126f60548898933f0a5c3ca498d88ae22724c0c66727b52016034806503611e563238a1b1e951b76225845911423a9c444452f95c6477221ac975274a374a0ccd6250f9902fe884850680c706640318435017e15fc752865c80c702fc2bf955f00c50f7615780a320a644ac4c0843128ba375a031c52f086a241c1ee8063085a10bc7cf87951e4d0f7646c805112ea0b54145934507b914be56380be886b448421a44878afa2cda222c2191ded10d64a58449017e10d4483848705561f2c536913b12ea2c049458685125a0b4410980192bc2255c838804e886b10d44188a1712ea2c049458b5a886b02fc7fc84450869121e49e84490a5e118c24388d88a5f118c483893d017e2364013852f22763c72297c0bf120e0aac4a590710dba354c028857f04322c049b6958b184a2582243c907129602fca4a8211036e255c83886dd1aa601442bf848705a22f2441886f5175a3f246938960890f02fc48382ab159e57844b044459296087c2be955f28e10e1e19b86070662345a1abc4871cd108ce32e842f04e638120f4c821162e403a0d7c4a7283101b66cd868080c7005c0368063100902ee33c8eff059e152c5004063802e018c05d80a7017d02ee00b80bf00c602ec27e94b3036d02ee00b806d817e02bc031c06d00c6005c4968017017e0064a5981988157261c501942c80c7018c00b89750cca005c055806312ea25cc1ab881b14da01b424a868505a202ec496821718b102ee00b806312ea1254055897306ae206c536868505a224b405d8233244e005c031897500da02ac24a8217035e07a4483435795061922119c063002e07744b98975015612542dd8233097a20c46f3894a83d30e1c4b940bb802e018c4ba80ab092a07a42b7856d12e611144b7406380da005c338806303d2143c376892c80c726f42608671002e02ec03181e70c6614441ab406d802e246c297896903d201b44ba8671097626f426080bb00c606dc0c786330a2225cc47882ed125a0bd469741e9802e06fc0f480be80db14bc00b806d017e06dc0cc9227097231740c78209004e07640d5805f03ee10242d7406d802e02ac4b9864700da206a35ac5d31b1901b653684950cfa005c03693450d0a0b4428886330c5e0d5e63b892c835f064c35a853e80db01b400b8199002e0772036c67d002e14bc4b4891b015612544cf8973131a241cae5922712962a4440d882114da1d0c1198aef0a6e23c419f81af06ae01b24cfc017017e19d40db498d8156125416a8d048a5f005c05584950a1e26340ee856d00c625d4297890705aa4d145f04063937a018c58c498d802e02fc287857d131a) (ReplayFast.packedGroup 6 0x84c0df8c251ff506fe33c8b190c4e06fa612c679244e3e9c219908f072e48ec0a082f29793044c33c8bc9244e3fec7d381730a3a10cc54e8397008a05048474bc9822619e45e48353043650341674bc98cf2044c18982cf0c66084c58c857d037f351c29e81eb058905be33c811302e63fec6238bc9037e05bc6124c478cf25032612c67914aa2e041b6821a9793017458c851102211f1631e87c504d5161606185852419040e318810296af18c48028c0495c7167c37e4ad39d6e23b492b8916957f464c37e4abd81fe1c0c3994a938b962af478b455794da155a541c23f0476077a52ec2d32a511f1617a8c70802300443e2471380221c4a35dc0110d7528de0088efc946300449a84a1b802242f20e4c0110391273600890c0937b004483048138022204a4cbc011132d1036008840c9373004466c476d80221db24dbc0111e4113ae00884ea932b00448fb49818022496a3d1c0110f4522f60088f7c917300449fe48b580223dda458c01121b11dae008876a9153004472248a580224092450c0111fdd22760088f2891330044760489580223b42448c01113291c36008870c911b004469446e980221ba2383c0110e0d0136008804c8e070044381470580221c12018c01100611c060088700911300444db46fd80221bf237fc0110dfd216e00888fd1222239c6dc895e902f527c34047d596d2257c4a492a30a3d1eae48a805112311e5e170903f238119662c186588f2b103c3ae47418a26444a347c0950a22065a301c663274514be2078497089a3182222c41714b10a0e2888d3484ef0fbc9408370836b15f4aaf8b490556064424381b181924c720ccc511177901ae3cf900880d3016c02e877b102101964a8805112a5014e94187aa809358244dd40478a760cc43a0402d909e3d32011c011004500ae4dc801180ca004445a81b1111a00ac13982ab055e2244444802d1172337c0db8053114900b60d8888d002222d401582ab11220abc444827305aa14bc3ba87730ea629b41128b57010622846ec84950d0a41644c0402b802222d40d8888d00d20124023802d005601ac5338cdf08be15f42bf88b922f222747b388b10d4a16849ed8bd915ae37ea035c065002222d40d8888d114206dc4528497113a112c035919111521f343e5820d0dea29b445c90f7221e199c5ad808311320b44448821312f101ae1a2802d036201ac24b844b202e2eb2033c85b0f9901960cc80651172198c0d8888d002222d42bb8067036a2b5451b889511220be413a852f05aa1dd43058753092a12ac11988a0836b22e40cc86a5002222d40d8888d08c6117c44488a1088a460c4484065802222d403289bd1121019600888b500a206d40d8888d04ee228487480650516118c444427783321a940d8888d00222c0c45a4065836a06c44468011116a43a422480650092011c0168067005608347a88f67113a22241a28089201e3c9407041b5833206c44468011116a01a4033827305560a94448889505f218fc3ea832c833306c44468011116a15dc45e93db033222e436b8abf18161964444889104e637540294199917a004445a93db0cce126c0da927f033106d600888b50362223413982ab112243f42974199913a4f6c45e849b0cce22c40cc88a100ce01ac7b8844b1152143428787cb14da2d6c64792551121066600888b503621a3c446401184ee191c00888250de61e5a008c2770c8e06644588899104a1bcc45e86770f2a0bd400885db0c05004633b81b504ee549c168828303560b1c1098011112214bc45c419984ee00b40238049005606647b3864710423564034806b1971180e0da81b1111a067c13b806900ce180c17a832c8c0706d464f86d4833306644588047009200ac0168603102e3c42301c89d08ae09dc0d8888d0a1e180c3238821162e15c48a1900e8c07164c0cc88b104ee01a403586030c8d26362e2903a8fab467c3ba41998faa4f6c45e82770f2a0bd44c686490332208c2688d1f2262464424d88b88fab0a0c44a82770faa1e5e141889504ee01a403382f906591b766c1843306aa0d4c6dd90b8836b227422b827700ca01ac3248821162e3e5444e84570332134413b864910422c5c411872b036a22a403580671a3e143424a8643036222340248047005a00ac0d48f11201e0cfc36e88a1092e12ac45293db117206fc3cb8a5d088e22c44d085ab2a7d1b7613b806500ce10fc230843322a622220dac89d04ee0194033806b036a0e244508361087e118436e8446933f445c219481784ee01a403589891042356465a4805a22e14ea3cac283112a09dc3ca479784ee01a4035864d1042172c6b04795a7e62a4ca1c4283931a0a0c448827703622234034806500ce192441188250e56347c37991912a4e0cb4297849505a20bd445c8899042e19cc16492191f3e22240708089114210cc35087158ea218d236ec0b1269517fe08e85cb14622622142c06110590a0e1418277050a01a403388250de61cfc1964285931a09dc324428384ee22240338065131a06c444682831152349c04180e10e56208c698889c850722244c6821f049609dc032804700ce00ac44e81b50c92208c39580df01221c5405c4277931a0a0444a8277117a0a34448829911120424182889884ef011c024802b005a06c44468281112a0a64444828d112235d40d08f1103d3)))) (q (q (ReplayFast.packedGroup 6 0x43fc8ea42f180de018c0e186d712aa034446682f1230624fa178c06f00c6034446681c30db6254436b895508be51b447295b30ef2105449840d188c651b401487870bd101be1ff895500de03444a8857905e20e5406388fb01be0374487439581a225442bc806f07fe25544a78f3b1f8223ec153852685e30e5481c40df8c7e204a068c1c307fe1a942fa86e080df0bc447288cd052a0ffc4aa86a523a2070c37081850af201bc068850f018e23ec6388931081a0d4c00e845902322df42a685930b76396433d88310e4e026c02a8a1701bd15362878b7d0cf6031c799819503ce15341818dca8a9b143c2bc8a5481a301bc1ff88cd12aa253c06888fb0a4e15343178d8e8a9b0ffc068894f12aa23ec2a685931cb220c46d1882a8a9b253c0e183ff12aa034447d86a50a4e1b842bc914d0a6d149e31e890f2072204a068c94f03860ffc35286e10af20344487903908be0bc4472863d052a1532037c2f111ca233414a81c307fe1a943708185127e4a0c2278955230623ec10c894f0002084c8e88931003a01bc15090e7226a02c4418883f01be464c5b9872913aa0042037c3ff12aa113c0c2903900dd0bc61ff89550d4a15f4293899b11f60aac0c88d71004e2a2410c905f2506253cac486170c7a349c10894ab0c5e14442e8953301320b441788a2117052a260c8857d0556076c0ef81ef03ca2dc45ee9588933715f4aaf8527127e0ffc76489548a4f15f42938879854a299a293cc5d004e0ffc4aa86a523a2103447d8c6f2a551036466890f04fe18fc81c845f191a1032276c18519910ffe67681c311f6083447280010ce60ffc4a789d7121e1bb42888d8b285621e21ffc50f041a18d40008e47062a086a0e1c1c300c60ffc293894f09da083454444ed933625442bc81c300c60ffc27689550cae1124293894f119a0be46ea8f47127e0614037c06f112d266e0e1806323a2149c4a783ff09da338c466452789da23340e1806307fe0be431f864312622aac032852711ca4a344cd4aab8ade375449f8931230a13b446689552506460c47d84f70556254499e88e489db2aac276894e955755cc0e1806307fe0be431f8a8912aa204c5c388fa95131504472824b0c8601446f389d7000202a45d243ff921e3d4c00088cd121e2bac1ff89551262190c03288e50ce638ac59a95f9092a2bea1ffc90f15d623940e183ff12a2035450a8aab129e2e2c47d43ff8af23b0ca9e88cd11f615e48c18dd5127d070e1ff81c30d4a00043ac950915121b32276c4631429070e276807512a20ffc36882f50386253c6f988cd1bde24c44878aeb11ca334c7f54df3929e55cc47289311aa63d4c48741c387fe070c00043ff87fe143c2b7835721be13b6352875887ff1a943ac83ff1be615e442784ed0bc655ec0f895809be7243c4a78def80ea254449887e311ca15f41068dd512aa456c49f43ff929e2bac4728001060a2f7c1f9812112a2386c83b895517622e2c1ff88fa82430c145ef83f3024249826f6c5951941379e44089528287050c17482429bbf0d546184dd78172290a6e2ced3254d1dfe446877e9b73117c6614db7a10a4052689d11314011f9e3f38d12969f1ca439189d5169d369e40087fd1b4731ac5a7ca2d169d363e22f8a7b28da362c28883531a6a4bf26c5c1192856439a6b7c3c5156f3ffc55b4d619bb2416c04194072029354e03d80750fc534be07180970a222172071c465055a038a694d08f09e134862789356968b117c97e8cc1279640549b18b4494f734841a98a7a9a43446c53d4d0399f624524cac18302fa265267fc11904e133f605189fd0d2e2f52672c4032355338e13f8da699b3017c2f0952095d3010c5744cd39b1642ea665c2110b352f561548bd4998f2ce400046e7a992117c3734cc199be32ba65cc6a103da27f265ac05f1bd91d1620a874522c132be1588a669833134426a8b2b1832254a654c79b112132461b687dc848b028c154819104891f4e6ff93850fa6102219dc3550675321e3d6800098ef23144858f0f11b931ce43582ca84c304641308080807f00fc2d781e110cd31c62878ef298df064485182ab1aa210a41224a8181460a7c2308a80966f15ec14e8b3698b324f44b788d922c223c2623c8bb0c99309626b802a97930bac29e4a55962a3c7c81a80048ec71f343b18b0e8fe732dc22b8d2a8ec705f40154627830a0a648778d3089ff329c49044f991f60f5e4458920874b0e9433485cb0c7a4dac356883f107a31ac385854307ae3a1a1d2c6690b9618f427f8c1d074a1fcc3858a950ffe191427c85fa874b189c0ae88910cd23a1c6718e0f0d0204bc1d2888889ff20fc41e8841152a29b46ac86450d0213fc2fd46278cd2172c31e8d6e80af01d402b451d842e189c002433b8b5a14fa0e2c9ed086505be20585b90795044633c81130222084c167817327ca3fea088c111022619e40b7867d097600547d391770a3a0e5cab681c5184a48ec2d986a082df044c02d867902de09ee69b8763205d05be0b781110226016c33c8d3722ee124c3b1849506761bb402d8d37002e4d1452a843f016203042248bc928c6206c40c8a6d135206fc4828bb904f52f269eb891712e2240c80d8c908c4f0c0c16741bf80c21a02088c21b0226017408881731bbd05be33c8bc902de2a741a98511179205bc0898679059e) (q (ReplayFast.packedGroup 6 0x25b449d80eb0c5a062c4778de112bd03ae4b6893b129203ac477807d12be01d468d40eb927625242258017250625b406e80eb12be2b2495c87ae81d706b4287856f01d6226a0d4c96d00fa23bc49d801711ae2bc40d4818b2a8106a614a893b08b225b47cc801715f612549418d6120b61ca419f94b6831715bc287845f1d3e45141b6852481d701f4477893b018e25b407580e30e8a235a075c0c712da15bc03e88ef1276005c941933d1e76235a03ec18b00fa241406380ea80fb15f4aaf88d703161af448c827f002e01bc03e83bf1291062e2be955f11ae01f44a48017250601bc4b381b5120a412451c87cb03162aea03ec93b0afa557c46b845915e2299c6ea845f054a0aac36d8f990352142c55d84d1092a280482d842f081a401c28795cf00f906a649d857d1baa1b6c7cc896d14ce0aac152891908be557c3e687cf18d6356449580750bf6164c0d4812725f906a633b955b1b1a259a03ec57d06a614e422f81a9202a01f436741a98a1e15f432e8657037635a40d486bf1a2627ea4c9c33f2a190dae1b58636930319dc18482ce91c3144492a43338a220ccc29b484d8b5a5552409c50f0ade50a23f4c1370f1d1f6e10986771ebe090c163813500ee0c240044787911a2b8a363c67709c91956109856f0aee00642e78ebd147a049432a84308d1330a45ed88e08cbf25cc30bc93d11b216fe01d88f08b470d0c37e453b89864542293c4c5137d0ffe382874c82d31c743864161a56a191a07bc16102d203da0ebc4d509a224fc4668f07121d01be0eb807512a201bc4a68ded1261075e037894d00a225541ff88fb1102075a1ffc3ff129e062c03243ff80a2523a178c21304863d7c0349533026a002404a41cf9d1a253a032c88100c9021e25784b100550196321808700ca2554037894d039e23ec0ebd2f320dd073e0318643010e01944aa895109ee0bc2043c5f5010e2394037894d02e301d40de40f580c6190c07a806500de021c0b8890f0c7e253447290391c9d03d64aa806f129a24c407a914a82e3104c0e7895503ae23342278171250601bc4a6808711ca24c41a28a1911f6147c3ef89c9148e20cc2118ecd0d090dd606a941a85e301bc4a690b3129d075e04385e8839f33b447d89310826021c472806f129a28642f488cc810f24c432181d700ca01440e7893f010e1254037894d06ea1b5c178807518fd0dd61ba857700de557c01383ff292a0de21ffc063039e24fc04384a9095a0ffc26c84db00550ffe031890f0c7e075c0e7893f0c860194037894d068a3ff21bac94f1262075c321806f129a073c49f957900c9075e0e79283010d073e0e788cd2abe15fc4a8862d129e01bc4a681d700c60dd41ff41d7839e2334aaf857f12a201bc4a6893120c6021c24a86d712aa16840eb8bdb1002121e3ed905a83af073c466955f0afe01d20e7c1cf2756075a178c06f129a164c2d08be912a9075e0eb80cf010e125420641d7839e15dc6ea41cf819e073c47d82ab004e0bc40eb916f0aee4a7c5a181f12005075e0e788fb019e009c498845905e201bc4a682ab1262253c043849519be2b1c82d8dd9202a25544a8833f014a100c2d083750a32075c03187df109e284c53e42f1819e021c24a82f1081b416c6db8dd885e3073c24188fa839f021c24a8cdf08be416c6ec8955067e020c0e789510db6018c8aa89b7121d073e037894d0b4214643f08a5305162dda043c087127e0bc483188cd12621164243840d12a2073c47d806f05162ff40c287cd0e4e15dc831845f14ca4bf46b082a51add121e043893f05e23752206c087127e463c178c1cf11f6021c49f82f100a215fc36d895500c60b5482c88370de6557c4668e5310f240e2178c087127e0bc41ffccdf12a90bc64a8806f129a16840e78bd111f509e622f905b150a13320e7c087127e01bc4a682ab1262337c5638a6712aa254413c8bfd119a532450280a30d8e073c1e284cd028a092213ccbb30f99070e16b8888810f021c46682791262112c0e1895500de2534231865f05e109e613c89510db6018c2bf81c312aa021c466806f129a24c41ff8f3b11f50ffe3f4905884f3070c4aa806f129a22047b841c3810e23340d6864300ca24c40e186d700c609e47a8894e84f301bc4a68403068a112c31e85cb18fe118c2d190171302106c3c8862b1a723b9c1b08dea8387021c84588cc810f070c47d808719da2552043c9310cfa070c47d827900de25341ff89512bbe45bc03191d1129e18f498c80870f9a1f2c3e48c6b14da28b44268abf08222232043d319030a0d148228c831ef2103421180870055103637a883111710ffe037894d04f22d4a178cb5312a109e6229893083870224037894d0c8624c479f87af1392070c4aa907900c9070e3d986f514a620c40e1905905aa018c4c98c69121d070e037894d12a21684344406f92620bc447d83ff01c6009c13c806f0556121ca95406f85e223ec1ff80e3119a23940e1806f00c61b6c3a2895084f301bc03182f111f60ffc07188cd08b2009c0e186db12a2100c287856f03ca239400e829504f21ae437343ff838601bc03186db12a21b5c17888fb01d623940ff89552506148a075c57d055606443488a89004e03ac6bc863b04925454ac6853b03d60d442df43959fb61432178c06f00c6070c36b895505e2243c16a86db12a2) (ReplayFast.packedGroup 6 0x12ac16580d5037e19f466140eb882606dc03780632bf203ac12d89368e8b01f4031867d08262c0425587450f7657e41f481b700de135412d8935126e23dc464863d0b962bd4824425b80c6104c0db806f09aa103c33e8b010956096c4b18eaf1a921ea451c86f5145a1f2c4508a1d208a223212dcc810f9a1bd412d85c08f7701f433e84131602018c25580dd00f6118c6e08b590c9624cc821825b12b11d1603188351a3e1d1406e807b08c637043259101165a32023a2c8351a3e20c437a806308260fa40db86d380de352450784d520923cc203ec41301ea1b4c41f86f50f761d1403e47bba6da01f6369883f0cfa104c580807c8da7018c26a867d08262c043698f188e6f4db479e46d38da61cdc031840f09561d143dd8593024e0cfc20d844b0aad1eee33e841316021ebe6fd807d10610e8e1d1844b06951d16369850f0ade018c26a840f0956104c31f890b0896106c19f85370b2637ec41a8d1f1902245410c93f914d631c239bc06309aa103c33e8413160212ac3d486f50efa20c423a847713761a1407d82d10b1a1acc5ca80008e1351bc5d693248da7018c165806f081e19f42098b01095606fc41886f50da218fc39c46d192162eb448846cf80ea33540df40f5988203d22abcb1d12150e1e33e8413160212ac1c3445380c2468220fd067037d0e1e41e837994da06fa165c4131881066e17c80de81d7128420984690cfa135407589351902155c3e540eb89aa199c6c340e79202230c47b88f911fa125c6328bac818f57e446488cb119e3d74631407d881e1ce2032c4df11210036075894900fa0b2c032840f070e031c49d895f1256085c073819b06f2235c006845305422b3c64982dd032d0de6073819b070e57b4495419b81d6252403e82cb00ca103c1c380c70336037400640e7870e24ac10b80c7054a1b3c20f8ad524ba039c1bc441f870e0a94495821700fa03ac580897512ce4e9420f846301863c1426887c4883f24ec063896700fa25d49d293bf0d9e241407589490596019420792a311ae114c0448c7b083d1b3e06380eb129201f4951895f12ea066c9df8967274a42b4820419b80fa0b2c0328387127603ac063895f19ee066a2e6d0cf17cd10d64a492831759066e0cd896c870f01f44ba89190c7e031c0758b01070e257c60987d48337066c4a4438781d652644a442cb81d631020cdd2830f761b42075c0eb070e117c03e82ca81d70e1c46b80eb08b224ea075c45f00fa4554477838711ae24ec00e819b09a240bc50080b114861ca44ea836101d601f49df843483370e1c46b845f00fa4554477829515e203ac4b38975180e20fc42187271a3e37d46b040eb833603ac477419b8b9a0e1c063916f03361b3a075c5cd070e235c063895f035a1b4c48c8cf715e224145d5845f12761164075851f067e10c40418b3114961c92075c38711ae17343698919035a24ec00e8cf70fc21d1c07543d587aa2234a0f46d384961b3e2e68573070e117c63945cd80fa173436785770f311b3e4b688ef070e235c3a2893a8b9b01f42e6896d12ce1f9c4ba45cd818e173235ecaf31b191496782898b09a20d8499686ac870f0e1caaf857f20c601f43704387870e24ac10b8387054e1194782898b01863bb41f7826d071705cc0384387870e3a14477891912ce01f44ba863f018e257c4828b6f1e8624ea1c3c3870ae6031c03e8bfa870f2464232807d1b3e2ee413982ad120a01f44ba838711023d621c3c0c71e12257a18ac055010108562878ae7158a261c1c38118818f0e2c35e82150a1e15e40638c4108be31cc4318a54818f01f41c5821511ae1af4063890500ca526c18a89492506515218ac38b0d7a08542bc850f162a149403e845f18e6451452a836d01960c4ca3f8b7d0a9a09c42dd809b16ad08561c586bd0a4a15e403e897501ba3f0448c8273042a11fc032421581ba0c5423185790a1e2c540638029042a45146d88d8118851af629288ef071615e403e897512ce1af479d8fc1120a0a9c8e546bd91ae0e2c2bc86bd0d9e06dc53d8a668d9f0e2c2bc893b08b21494477896700fa25d43678a45202a02c45a781b48d9f01f4a4d852511de0a5449d801d12924a0c89b8c828a4b0e2c2bc893b00fa29ac46b84590a4a1af41528a67129206dc07a92832936103c6418c950f9a241437a87368d7b01f4639845f036e1c22292c07d071615e453586bd18e6117c699438b8a4a310449d896d0a4a1b3c2b7838b2abe1af403e87088d9f01f4580894912ea4efc4b381b72a6d0e2e03e838b08c6330a1c5c96d127623bc292894908963e6446b801d0d9e356458b8e7707160d8419f8edb024e170c92046cf8f9e01f449d896d0a4a1b3c368c9492506526c64046cf9362149622f896d127601f44ba86e10cae28542be8967187223bc6d390ba89df349c87343bf9e1236ca0dac01d148501f603e86db036a17842f18005109e2ca43688309000106d6594807d0db63b1a0d4c6db0ae6176c93f8aaf031606a431789ef213613bc21b8e4883532c542b283c32b02070462b418b8db6176c5578a750da610dc592407d802e2c4c4b6893b00fa06a44af88d708b23e6400b806f00ea4d6c2fd87ff100e1c2c68f8ce5221903ae47794bf120901f6075896700ea24ec4b68f99031601f406888ef0fc624620c5c07512da257c9ad8e1481d7))) (q (ReplayFast.packedGroup 6 0x253c4b3849b0b79148e4b18017129e317447481ff0bae259c24d85231269175e33786d71c5624922dec5bd12cd170622c89348b7b258c2de8bfd126916f683989628b731354442449f813e31144334477871e127c23a443b9046347c40c8a2d208d108675f9194880f087c1ad86ef00c60fa66679058874740f421783a308610d6e03186630cfa0b5410f804f22f24554139936d07b60fa4268843f08824bf4206833101620f1424a8db506b230ec2be835b0f310fa602782d500c6198c9b683db07d220fc41e875314da416424a8f6c87d339e403143db836e232c48693211d390e8e1e284cd0272273a1c3c4af10a90d6e1a9857f2abe009c03180cd081a405433c821b0cea489c2a580bb0a5a082413d81f503b109de31e84df1126223206ac2f91219014e289809510e5013e13b80d506b6245402989630c82013c00b806f081e01d460a435b84ee01d402980d5009e005c0378597216a20cc6ac930306b626ac49a435ba16a0d2e4188c6b297909de027816f0001062e3be900882df1b6c0a6c67700b3223c84d884f13e9014e0a6804f002e01bc333840f0cfa104c26384ab00b2062c03095f900a60dbc1b6835b073e06a4561834b02de107415590a32a2a020c21d8979010243149bc4053809e062c030814d002e01bc333840f00a6176c13b834b882657e4255867d1586106c6248c4a84ef013c02985e70bca001402c884f088e1d0420386b9198d014e02c8577029a104c02795f90316018406a801700de199c207867d098e12ac3fc85630ad206a41ad862f0c66067c03a85b91586213c0df841d00a61b542238833106a020c0738dcf00e23ba43fa8d1f12f20f3461990c50b220e841c683cb07ee14340f2c1830055062e02c804f0a1e15dc0a6801700de103c25584130cfa57e401381a903ca58a40008e650ff20db419e85e7067e49bc20d80b10f661bd43968831216a530202cc04f029a005c03781a900ea062c13b804f01aa05340d484132bf2005c037866711a6249c02c87ad0cb509de027814d035201d41a5801700de04846438618831719f433384ab00c206fc56188331b3a3564344414d84ee013c0a6818b00f505362fa804f002e01bc33384ab070e17d403a804f002e01bc333841307463cec7e083db0a1e05321d1c04f0bce013c231802c84ef0e8caaf83a3009e0d2c36d807b0d82005c0378667095601d41f485650a1e06fc56b827687d3035443643db80c226ac2a943a3809e0d2c36d807b002e01bc33384ab070f15dc2b78075037e2b5c2b782768697013c511800084ef018434440d581aa013c13b82cb9f42213a13bc04f01aa09dc85b800084ef17942f38777000a4a9461f8bff088d03ae3bf834a81ab013c06a80eb009e018413b801700de199c255867d00ea2b0c6ce81bf106220cc2ad8d5917b6146c4994277809e118c06182a708263d4c2f4898b04ee3c12075c0d101d504862cb89aa81d703ac16581210892113ca3688c31d5e23445c588c08597013c20982a101922e34000412181d6013c00b806f0cce104c53493c100b216f207ac305042e19dc152826b1a1e1bb2075c04f01ab0004033c6db0cee0484363404f8956018c07a863d009e019c06a88ff1b9223a206ac06308260b2c07580d4859701f406e804f095603d4314867d08262c04afc81bf10621bd420e8c790b82309c47e40d580fa037406a857300ce013c25580f50c5219f42098b010a1e2954afc82cb067e106c3d486f50efa20c4342947705a20064181806f2aba11da165c50f0ae63bca033c04f0956018c03e80d501ea15fc033817781ba0fa2033c63d0c52104c0db894f11fe557c26a917a809f12ac031807d01aa03d431e867d08262c0467b8211054206dc4a784d500ce15fc719955f089223446418185009e1764664406780c603d431e841300fa035467b81b7129e135425582a1042223a40bb80d12bf2234449a90e71906061414a801d0162019a0bbc06301ea18f403e80d519ee12ac314895919ee290449a40f580fa19f42098b0100c60b2c03780f502ee1124225844f22aa17a44644177843e135425581770d62137c87c87cb0a0e3d2418e870d221e1c5c2078831106a1bd468f841d19063a5404640f58956018c165806f09aa103c33e8413160203d41c385170bae416416a88311056333437a8a2d0efa137c23a847707b61c3438387810e66351466b83a30841175e26a8177083f4edc356438781ea018c165806f0cfa104c58084ab083e23f447f8aa923262c7c44480630cfa104c58086d3070e175c032441f81ea12ac03182cb00de135482c82d51062333437a870881eb12ac165806f081e19f42098b0101ea107a369c06309aa19f42098b01070e1ab207ac0d50ae601f42558063059601bc26a8001042e103c125867d08262c042878ae701ea170c3568ccd1d020b54224844f10ee3fca07ac50f01aa15cc20987d91de60cc462140d580fa018c20984ab01aa087c07a86d317c60002369c1b70cfa0dd207ac07d01aa19f4a4a82cb06e903ae26a80f481ab01f4255841301aa20c441a86f51a3e03ac06e8c4104b5170647b80891191096e369806281d703544158a2d10621bd403e80630cfa104c58081b700de352420784d501d6170431e8ce881d719f412d40d580fa19f406a80eb04b71b847a940d58e8a01f433e84131602) (q (ReplayFast.packedGroup 6 0x23140a7891508060a640c28d311046347c00d8b0f093a12642698c24829f1184224814f02e224620bdc17b0f0d05c600b890f0936033448b88c50cda518c442881b09a6135c5368dfb0d0a167c16b802a829f19bc36c8059121103360668919029e06dc48d8017121e24440d492d710b22452066c051036e246c36b814f035205c40669164836f05c40db891900a2245435281bd121e47cc41f855b029e347448841bd8faa06de0a781a902e2244c33e88590399053e0db8919082a15e448a81710352053c0de840d092a244c48d86eb153110560d4814f019a299c15881a902e2053c159901501621034871835514ce09cc20a819327ea242220ac495029e03340d481bd1216246c46292271876061422c8c771f26141a159ca6708be4bf4218823d100906f648581b7035206f42bc9436837b246400b890f0936180c48a840300ea3d820dbc1a902e2053c0db866f081a360c5a241b782e206a40a7890b110210340288915123605c49b681a91226053c4628495097630ec54941a9921a013c48c82b3019a053c7338171121a23140db8f81121e103c47986b727f105c606688dd029e23144858171122a10542b78911035206f220ac415121a06a60b881a8882b105402782b3123110560b88915019a23740a788c51216007473388f30562299c32e890d08920224537928d0e5106f6551890c835301d448a814f118a033446e890b0eca33ea0b8c0511232013c486885900a22464027890d019a053c22f8a2a819b05c40a788c5019a246c00b890f121606a422c8915030a100c0de8919009e511424d8415121a3f8c488845f0d2223ca0dec171019a246c0d48075122a242c66f820d121a346c48840cd819a06f433187aa819b1a940b88577029e23140de891500a245bc48c88f3009e0b540c2890d08be03343d9850f121627c422c890f18764a520dec6a502e215dc2fa8d57121a013c48c81bd11e60ace0548908837b053c462818502e215dc2fa8d57121a013c48c820d1222113c044890b08060d1455a8bbf1f0105c60b88495037a053c2064171837a053c159891908be242c2e588f302e20d6a2e5c2b3123206f45a48ac71222105448a417185662464301814f118a23cc9f88171106a21ac68f8bfd12290ace66f81bd921624340db890f009e3e040de891900a22454207814f118a1eec5fe86d70f9a302c37a93f8837b013c48c8051122a053c462857d121631943684171921615fc48a857d1222053c4628415030a1164201891902e2005c66f890d01120d147c08ab482e3242c66f87ba829f05c40a788f282e31a34742868d01c6244405182b3037a11942bf8915225610c424a8cfd067e24643018b54829f06f4346814f0afa15fc4888915082a337c48c414f856606f4328868d08ca05c42bc8a63122a244c0a786d71236172c67d87fd145a47cc03793132ac5053e48a890b08063c6c46e89190dc2180c16a8017121e126c5ad8833106e35643798d03134a2d7c0a785a5030622220b8c91102e22464301933520dd06f63468465037a19720b8c8dd00a205c2159c2b3121505c6488817112290ace346846520c6237432b82b3123201447388915121e1c442b78de112211c4602889150b0601d467d87fd145a47cc3378e2b12110ace3468465160a23cc83188dd0cae0acc48987110af22e2c48a471185661a34232865720c618142c142b38c061a342328b0511e6195c2b982b30ade2edc488468d8d1a3874486804f12321b5c48d871100a22454485840308962efc4878f811876141457286d08fab005448c47118d1a2434027891912161c4436b87bb0ade3f023ddc91b121a013c48c8051122a244c0db936d121e3e0461d866b1dcd1c4670e868d921a013c48c8051122a09cc15788dd03fe01d4ae68d02855b0b4c38841bd88ca195c0de89190d1a005c37087e7092a0ab43d9c7b312210ab615688f305aa180c3428a6d002e246c15780010cf2204c54c89128d1b0abc15688f3037a246430187bb121e0b5424d86850faa20ca0dec0150d1a190c15788dd08ca014445f891b1222245402b81bc8d1b243c23288bf123619ac61d87bb122a195c15782ad0c864004346805719f61ff45168f19102647623f3c4650cae005c217801512321b847fa86048fab356403a8d028f8b19ac75047bb80a22464027890d121e180c6cf8273055a46dc47947b380a22464027890d0a2e216220ac517121619f42fa85a1082a295c00b87b3121d105648585a10bea013c48687bb00de005c3e288c5082a2c0c46e44158806105440389a48f8b013c48686030c5a3a145db88f28f7716842fa87b380ea26aa3d6c355186d1e5e2b683568eff426c219838106b245446e647418e8224a23a2d50f13bd1d06918922e8e5b1cc46a247099b2a176c53a8f0d07de0e02377d245002e1b4e10987968ceb352c4a3465b8ada176c43244b3896622222fbc81b065f29b4413414f8bee28c4193814f065d18ee17c82ec8c33042447c45d98b9200aa2ebcc450c7516f67db87008a47250c02789670dae148c4ac8963211605c4474452392c6005c4a7852312864b64027849712ce1b5c03a85bd11a255cc47489352176112c40088070dea347c5c3841d083630cc62788ff01160d0401545bd809e005c4b38075129e125c4b1820d126a23a44018bfc8a47148c46885d7002e) (ReplayFast.packedGroup 6 0x2552075c08d0322253417f829f1242084c01086a500de19cc17085eb0486166c041893f23821b8c92f8495100a206c51c83d2811b0bfc14f8921011a20c454a885512aa0b84a55408d9242084c6e8808d0481030694183470d09023649082d105c22554941868480470a7c1088dbb0bd63fa2010c0eb12aa255c01087e9103629b44908023250656d43424023924200844ab83050eb2030447d8023129a03ac4aa87e9103629b469a897d222e10cc24a8e010d09008601080c111f624843ac8b388043243c0758955085201bc4a98023129a030447d811d0c5e18cc287894f0fd2206c4108819147229b43a189d513521f5449f9283232633c4340892105a213ac37d871700423114a998cbb19b500860378953089a23ec08e8243048e064447282b7019e15240d9808d245a00823eac50f129e1fa441089d5103629b4288863300de445c3ea892112fa10cc24a8cf105a234624bed1170a5a46fa459c185110a143426891e88fab01bc4a9811d0a920d84388d44f164503ae075892089df360c1aa899e895b143c62293af053e13ba075c0c111f6008c4a6895700de254c17087a71aba1b6449f8951089a03ac3d58a8b0e22253ca9988cd17ae349c41087d511c903ae4ab80c111f6008c4a687a70db2254403782e11aba24fc1098953121e25f4a7388210e8603ac466929920fe2392211c2e10426091c04f8c4514ee4f4c29e40eb80de254c011894d018223ec1708d5d127e243c109897d12ae1e9c36c8951243e19f40758185019e01bc4a9893f121e539c41286f3042625f41948eeb05ea239466d8191138103ae25694e7030a208c68f872b103628e4226850d17fa0fec200876b0256108c3bd80ea905b0b84490471184260a7c18285eb15161e3c135469182fa079227fc49509fd008e037895300461c4449f44ad895212b43b543d394b6108a1a3c0cf00de254c49f844d0852388454882d7103628e453686810b4e1c0438b8a5b011a108a011c06f12a6145c06088fb068e255421480230c8e206c55083d301461a4416889210426091c0cb851f15d22f1a348c06f12a60d1c4aa84290c8e206c536851725e61a0a1e9c06f12a60d1c4aa84290a2e233422d83d325e620b21e9c34712aa01bc4a9845b0852008c47280c108260b5c1e9867f17e90f4e22d8647030a208c68f872b19ce22cca08850d0e0200c41e987170f4a1a442024023868e25543f4881b14da008c5e1497981464e72011c0c111f60d1c4aa892104261d643f488231a3e1cac0d68429092a12c42578979067e2604219842d0106028c22488cd030a008c070498180de254c22b833f0866020c051886521f618d446680b106720614070844706fe2b724bccb4d0fd10d1e0378953018223ec1a38281052e0a6448788e5119a25e44ee880492f339ec051818d0a3e27f45e348dd85c23432432c06f12a6020c05188cd08b628ea1a3c957018223ec5e589510b2a01bc65289528183255c0378953051a24843ac886512aa0304460834712a103064ab88dd129e21944aa80c1129a24843cb895100de254c146894d100a20644d4850f0f56243c08e897906da260447293ad1ada49ba4c0c06f12a64b8c49847b3964e1a822ecc6a10d3a215c09c83070d820b343d9821a818323744a7894d12ae248443289550f2e25443ac85930b3201bc4a989210f560a343cb8951100a208c68f88211ab2206c55280c112f21ecc17e953b09a223944988b0f217605f40c185d892f3399449047b38f2e0dac002822306120b44847929a81832014411872b1042356449085c30bca179c0028309153a25e449f836d109e111c05880c118a223323cbc50f1b2a1e5c3d949798a1e0d4c4988537217615c447248dd90ca25543ac88dd12ad23a62888da891bb01bc4a98921051a2304429895091831b6402c48bf8db248ca432c06f12a621940378bed12a5226e287856d14a9223e44784d91121223e40d881914da28b437f86ac8f8701bc4a9811d20d22012270c4e10e0e1f0a429c853131121de257859f00d9073e41089d5039d21b68c3895490cb10a4323486386de2b2a42cc36f1e252156037895308521922402c06f12a6304449847e9885201bc4a9826784ce19223f3c16d13011eae16587aa8fab1d0c6ee47bba0fe25423d9c6d91c691eae4908217216e19dc17e85e50f0f083c002477b82f202cc06d47658a7a0cfc0094711915e24c20e8c1d10c8d1bae17090208da343141aa853d047e10ca35bc50f0dd9117622e8b2e8d230074048468d812e43ec15c4663aa66446232ec2170ef6195e3f482ce8c072064516866915ed172e0378953023a473c6aa42c980820d542198c8b1f3e01e4164444f83f205cc1f98004885301bc4a98429052e2392214c06f12a6172c2148603129a06440378953089e24fc226867d2506349ca55808305a21914538881b0c56270a301c06f12a6113c49f844d0c8a4d7c40d444f80de254c22785cb8502243a227c93100de254c30189511822206c550844f0b962332227c429048a113a301c42900de254c4988b37129a462460845cb80de0a644a94429885223ea227cdf1129910a6037828d12a51056059888c881b0bdc44842ff80de254c133c457126107364a6801712c106f6a8e839c836f099c5fc41a98dba10a46b24171809a0bfa0a7c90b002e243c066891708c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac00c86a50dc208544a193210c7a1a945758217001a013c275857d00324a0c3708ccd042a3822275c04f05a20b54af088f887eb008403184d52056018c01084d500a201d4054866b07ea125c31e86ad107e210c37a8d1f1a92096c231852486bf104c027800d085201440548021081e0374073905706be1354931802086bf0d7c4674429842e108e3398b8087eb103c47f84d5092e325446880d1009e125c006805110290f5e0be82fb06510ebe33980510dae386a0f6c8411ab220fc2ad85fc83af0004494412ba22e0bfa046c06312e50086010802f196101be10481ec805f248403789510042198401788c112a901be037894d025623ec703808c825b0eac28386fd020b04b4169822480df00bc4aa812b11f6023440d8aa500de254c14681d7020a25420ebcc211a75041608287c3129d04d64ca850c820b00bc4aa81d714ee047c0378953025623ec49085b52476164c3cb89510f56243c09a88e50ae2143c0468819135220846ac828d0042198408e83af033e094c74d815905ea3f1c2fd85c3058e0b1410d810506d600121d7c5670aca27ec2e181491f8e40ea0ebc06f12a604ac47d8921005e25543cb89510f56243c09a88e50ae2143c046881b154a0a3401086610a6e14e40c7822305a217647d586a0826b04ac47d808d104a1bcc4108d5900de254c146802103fe2e5c09a858b258e269209ac12b11f602344108d59217624c2095c06f12a60ebc49f812b11ca0a5c54888210e861eec21183af005e255401086610db249143699020825704d401789550256084414e882d048504ae095802f03ae2552095c02f12aa0084375890f124201bc4a983af127e539c41286f3103628e41408135089a00bc4aa821f004218ac1099119273a0644466894d030a3aec194876b025604bc6304135804232c4041806f12a60ebc49f802f12aa00841fa84950852243ca73881b154204d44a6900b010600bc4aa84ff07e904d61eb866114ee0ba409a8f5f204110a6041806f12a60ebc49f844d00421eac27588cd2a660a640c28c5b10461cac06d80b1085213e4a884429853a10a227cc23b15162482275c2110042198427586348853084421444eb80de254c01083af127e1134041862b0026311452d894c885309ac182902087eb01bc4a983af127e1134010862b083a28e490b43af80de254c1d7849507ea028c21388cd08b60a64442864909a2208c395886501621102211ccb100410fd60108cb1005e25541d78d83129a27f4010806f12a62f2c4a890210b2a446446e818d12fe32921d7c02f12aa008433083af004232c4017895517962544037895325b6233414c845b0042192441089d50cc2047481082130c6a28f44d9894e875f10cc19f82ff075e0f5e6539020875f25342c989cb10090bfe21986dd06aa14d4a1041cf91123e1a017c665004300bc47d81cf12aa01bc4a9802105fe0986146811d152e192425884af103228b44448411111d073e010802f11f602340e7802104c240e4490821705ea00bc47d808d10362a8433983af119a030c138893117022534503893f1646157c37643d3a346141a1d7c02104c20be417f806f12a6047401788fb011a206451684111046347c3958185154e1c3438e83af017231421d7c02f11f601bc4a9808d10461cac08e8021103228b420882ff04c20be468f8185154e1c3438e82f1111a1efc81c82f5124219cc33e826709a222141d584b685e302e45d34267842e1bb42898a9d285649cc138426185fe01bc4a9811d004200bc47d808d103228b420888250de6208c68f8821162e2484339828d14ba1ac44fc84d104ce243c07688cd030a273437e82f125561bb2076c0c3042e3c14223836d1e163bb413880ed04c2043c6024347819e31440588f7e85e3111c498836107fa14341d7838284cf00840378953023a00bc47d808d103226a45b7408d80de254c1468266805f01bc4a9808d119a116c14c802f10321922017c08d119a061403789530532116c010811d145a104401789550c92206c4118a9514da347c553888d03660b6e52883ab0df900be516802f03af0bd41eb402f80de254c08e80210822023446686b113f22a3c0eb802f12a9075e0c2806f12a60a6422d8021023a19243e388231a3e06ce45c80c1a3522b62017c18500de254c14c845b043e19f43248823104a1cac68f86f3065a0ca44e687490ece1e8416d802f025604bc28685f9080a1174100408d9242084c10f80210d4a01bc4a980cf011a243c81c80c10ce60b840d9897911ca13e487a8069114e4bd4694863b129e118477a8440836701bc4a982810042047449f94e7103228b44d48411151e2262075c11d1131030603789530042023481c8955121e0a043f485cb103629b41c388b8811b2484109806f12a60a7c04688e5052e0304ade80eb12aa06cc2cd80a306aa0b441fa8432836701bc4a980eb12aa023447282970042047449f9283089a2a4421d881b1032208c5368a2d1a3e3d244cb40eb853e248406095bd008601bc046821300421a9433982e10f4e16d421182430dc6329c347884d0ada33d2060c29f1242084c01086a5018219cc170859b05e1030604688e500de254c4a68c1b10da206a046c24b019e087c010806f12a6047417f808d0322253407589550852192440d881914da28b4060841303ae1cfc35840c18182) (ReplayFast.packedGroup 6 0x299c01a80a7009215cc41d8035014e009415881bd0542194c088857304320a94002805104364ea45de85cf10a24542152c67900be32d43198513022a2dfa150c71b0ab105de01a8025009205dc2b980a7195e06f20bbc881004a0124028800d02ee1a04418855b0ae6029c0de8035019a119443580630c7e2da442d41778092014424d800c809301d401280a7037a00d40bb8021002e0054370804914ca2a8415887ff0d1201ea024c1770042005c00a8025001a018c03a80a7037a220401a86e1054229946ea87ff056238c4536807b20b61254024417780ea029c0bb8639001a37ec41888330ab63564150c689133905de01a80cd00c618fc03a80a711021354356883f03da1d7c82788ea815b135493e8edc804b02a400681bd004a13dc37080ad004219546ea40ad837a02a4012800d006a13dc06680630c7e220426a94c31b7220f4030927c804b19dc01a80a7037a084c74280250dce18d451e82a6814f06f424182a102ee06f42bb8dd508be00d437080a70a1e227c58a89f10fe22cec05683532ab6533c081c09b020505de0de85771baa0a84006862d006a22040668017005e08640bb80611bf620d468f82a5054e020c24d8a0c854f117c0338ab708610a9624d924682ef143c1508577037a18b437086771cca556c1618127180205dc1e4930905910a8666f81bd837a013c0068639037a097601a80cd00c618fc00c825c84f3086c5c0425d8042103c82e41bd8032008401a80cd037a003405488f904ea097423f806284bb06f431c800c837b006401081bd043201d44a28597135624ba10cc6770ae6176c91186db2a12520c1e792a724fe188c1f781c10ad106f633e80190042220401a80cd00c618fc9419321163a348c41e894514da08645ad88f881a70f24069418191ee42ec46d417786120c1c056406788be53a201ac035042e19e40338635030205dc15382a1037a40f44c841bd82ee0a8401a8181054e085c33c80670c6a0c0413d8f9f132106060bb8035042e19e403386350a1e29ea0bbc177042e00d433c80670c6a299c75e905b03020ce42a88d8a8303019c01a8111260a40bc1808d4082ef00d403382a514ce15f42bf8577183d03763c780d1826e343201ac035060a19dc033821701a203747d7817713fa0fcc3f382e313c602b206ec0d1006a0c1410b8ae91a1a051406e8a7f0f1e47c206ec14505e5034601a867700ce085c31a80d128560cd482d40d1806a19dc0338217060a29fc13582a7207a376201ac035001a19cc03382170c6a0344289845f28562804221956d1f610346033845f006a00340338cdf006a0034068806700a2160c0c0867300ce085c31a80a90a2a0cd497e40d1806a003410b80670ce618d428780d11b1d00d6033803501ba19f4031825d165a1b8476581bc84bb037403180350042019c125860509aa06f6031825d0c7a06f44ac425d8042018c335806124fa20f43569489037b008424d8063178620ac41a8a2d1a3e301c46881850b82141a06ec67d00c600d40108067037a1b8457580dd12c63ed449a40dd8cfa018c01084d50c7a3cf441f8c6b09361b84765866b103e0d8422f80dd088602c412e41bd8af2019c43c80630042135424d80670af2060401a866b08be0acc56d9015016209740de863d11a224d447f82d508b213b212ec83f107a1c9c5368b5b11b6230c47b81b588b206d20dec57915b6018c01084d50936019c0c080350cd6101c20f40358cfa019c01a856f04f2085c033856f0a1e227c0de8ae704ba2954648854d1f2e372a13cc67d0f3100d61ba867d006a019c2b98181042e117c12e83a304f218bc78f85dd1afe15848a2425d8ae6019c53383030602097443180ac84f315cc3fc80670302117c10b83a30c5e29540878279075e0d6213cc06704f20ebe42882c4806b018c1ba8061004219ac2a98075093613544d580350d9d0dd633e8067054233dc3708a6486bf48e416240f5a85609c206ec3750019019e07a800d01ba013c03388e300320084333816f128a01d428088331ab242ec49740dd80ce03d400c8063001a013c010928326420fa431e894301ba232c49783af06bd0fa6031804f1a4625141d7c04f0cce17a4afc88cb030a332428382d50f9223e451684f7181a250a1afc9450b2e33120bbc6d70d8d03d644080f50c720eba07ac0f501a202a402880670032018c21495f914d2391c288942b1b164b9c3298b35092a05dc12dc8e3128a24bc57d88ca82ef008420781771d5e24045768c9482ef103c31e84d51dce23dc64a88c881eb019c2f480a900a20064010888100ea03d41d7806327061354a7c883f10861bd468f8177092e4c5a0bbc06300421354afc825b203d03d6028807500ce006431c806306be4c5a033c01900ce05dc1d783f480cf0a9410b84eb192e003402784eb00324a0c07a89410042199c15280671286018c31e932122f211241f484f9163e1a1416b888909fe210c68f8507030a29ac46544ff8c7a224c03244f9905620d45168d1f0d62141c17a81850c32232a1f4c63d0cce0b545ad8cc9105628b41f4831f0d6113ae006804f01ea25044a285a10032008433382a525061a0441888350ab6347c27586e124060f42275c00d009e006494180f51282168410b83050a3248644978bfd10bd085642790b681eb190c10a80f501190856006804f0afa)) (q (ReplayFast.packedGroup 6 0x4b9c040810f027603cc07880ef03aa533a028c5f50091013e0418a4c809300040ee400d9b0630d2000c00d000100d636694a5109d002e0058936804b005c01740198c66014a00ac8e7119e06d4499400d804a00d4024801502de018c9aa8067002a05bc0318025009e540401a80cd00ea09f4a6680510092003400c845f00c222044e28f5880eb00540b780630ba2013e00c8049002a0144006806102de018c4408b0d002a0144006801900920184012803502de4db40318881299a2bfc3578495090e20fa00cc049002a0144006804f004a00d40b780cd1c12250c6078940802b029c024807500ce01f400680150042009401a80cd0032018c34c8b1d0b2a07b200cc0a7009201d4033807d001a02a4012801908be00d406686d714ca0ac403d8829153e02bc1df88da815f2eec35e8202814f012403a8067004a00d4066895b11ce2564a0b89e880fb01240128881006a033403e8017005e029c4ad80e312b1029e4408025009200640338061138a1ffc3f28075006a03346c68c7480fb01240308019004a220401a80cd00c64db458495d4803301d40338049004a00d4066801900fa013c00680a90562196436b825c80fb25144a188e3000e2eea00cc07b00ea019c0248d99006a009444080190042103c03a80cd04ba1d542914067809201f466f80a7015e0084006807500ce018422f80bb00f626ac47b821307b902ee03e8cdf001a029c02480af004201d40338061004a00d40668dfb106231ac05d8d8d11fd02ee41b86f310663564024807d19be009405380af0042003405d8677006a033410982a71d2609fc0c280c705a20ca417a91f11d563cda063c2ab0fb502ee03a800d00c20094440803500c64db405640a780ce0094024807d19be0034030845f006a03345358e3302de221ca6b806326da21ec0538aff263e008424a838d0cf23ef4248406780fa337c006845f004a019c535816f06b5019e02480af004201f466f800d006a033410f806108be220413a82d5014e43740418067086210bc266813f054e0d64aaf9063055e0cc407c843f170a071c0e986bf0d8607ea03ec07d0092250401289430032008401a80cd017601d44a280071bc502ee0248035019a01440b7800d08a6018a03ec04f001a014403a8049004a01f44f9895880fb013c00682510ce602a40288019004201244408035019a01f436b908b0d3e0b4407386410042103c0b580c680fb0064010840f23ea018a024c0f70176012400c8025006a0444028816f001a018c03e93212055044600c8021004a220401a80cd00ea049c0548a690c8204444a2840f18f9044632081510222103c1e08608824f57e40069283009e096a07bc0bb009200640128881006a0334321820d16920034027894311f224bc32082d525060f6c342808d106604f46ac880d1289038e1a58500817702ec23180e3001a049c1a8821b1cba492a05dc0bb008203dc093d5c108c6192c024802500a201ec03a80190042220401a80cd024e23fc81985231002018c3af95aa824f34f42078110817702ec07b41119286238c3f1892e81ef0034071c4630c96013c02488e3125e00940278943003200d40668d53027a018c99095068177118c3258049211a29dc33980a90032217461882e309921a82024c025006a117c024851106a63dbc5428431010604440718c5d1de615e40148127017600543398e2b14ee1b5c328853d00c64db40b380f70626351a0b3c025006a220403d8b9f019a00247e28d4701620bd43a78c54824f10c402180d31a5d02ee62e80e3092a003426680170176018a088c45f00920d4c2188a850a2200d46458b3911c219e408891e51d2e13c2088c04906a6144422f8a850862322c59c867901523dbc1898127140205b40884127967219e454280a9086200d42a58111899a034c29e823f058902ee0128881006a03345068ba4814f009401a936d00c6117c44080cd178a535c05640498092086c22f8025006a029c9bf9113086210bc05d84bd028a3a24690805f062e0b1205dc0a726fe019c0229423014e4dfc03380450176117c218944f043600d408893cb0ce64dda088c45f19824dda05dc0a7289e4dfc013845f085e10c4024821b004a00d433c931319c202ec13d863527ca546c0f8852d03b20ac2053c45f004a4bea024c45f004a01dc4d0918a804b04440248593004a143c0de856f024e0d4c0bb82c50436492c0b38055014d05de74f83132c09029e22f807726ed00960de804900c2003433981110b261a8426184c50d3a029c01a845f004a10c40bb86511ade00a483d417788be10c44c883590662476a012c673037a117c08880490b261a842618015004a00d42158177177a086466041778a260db4957843e822301242c981bd0222018400686732476130c34d81770c9e416c033834f043352342a8945282ef01240888061001a19cc2c981bd2476130c34d8035019a1b5c031863f1102014403a80150042009426a86ad107e1d4c10182d108be08ca088c0490b260094053850f0ade3cac29c4049910200d4066804902ce0084088807502ee19cc33b800d00c618fc0564177809206f401280a71025059e01280a7037a19e440941118432014405381bd009200a42b7850f004a00d422f8e9f145645146d88ddb06ae13c40b3816d14f20d7c4334049809215cc0de81770042) (q (ReplayFast.packedGroup 6 0x392a272cd110375137e559816e896b586c0dd44ad915606ea249d4870315123616586c8818f114406344878af6533a17fcd8305fd11de337870884c7103c23b41b784c606da22ec29b08b909fe13f877a86d7017c1b544858c7a17c2241c66b09bd0ade17082b688ff493c31b447da70206ea233c11d09691196a8a84ac88c7144c95841258a1e049222fc66f24c9114e24b8bac889f19cc242426f854609ba215ce410375107e33b88be880f176c8d243f58a1e25da17ec67705f90fce30681d687d351f40eb43e5a95a02321eecb3d024d0f6e37580a6879f0cc497c43a39d720762146c28d078109be061826e871748641c583a28793123401043c1862e3ae414c88c311ee0f041e4908324310f2675c831704e60a6446180c304de4c2c08e82f507920d846d58c1087933ae418b819d0186111c64f8d37182252b43e8802087830c5c75c82991186420c1d1426f83424974137863302320db4958844f088d0c8e249802082471b6433784e50245005e1d78317002e535c033802f10362c6a00bc0170042043c1d7930b023a0c5c1e094ad181a13544218ccd1a3e0c8c47b84570a0d0f0603388f4802f029c14c88c326160c5c00b94ad29ae047406188f708ae1914410881913aa28b4706881e877f15d45628633192d0ebe482828d03750e8e06182a304d90dd60e090a9031503d631981a30a2603d21a3c0c3251d01d6a278074800300041a3435f80023dea1adc0010d190d2e0008740866b000433a431780024ab2189c00115a50c1e0008c1885e7000443a42e38002197a161c0010b090ae60008f7e856f00046ae42b580023f7a159c0011d590ac60008c02855f000440742ab80023d52153c0012a850a9600094428543000451440ef800203ba13dc001203509d6000886084bb00049ae425b80024f5a128c001273108e6000938a846700049cf42198002528a10ac0011945083e000932e841b000494d41fb80024c320fbc0011f0507c60008e6a83df000459541ed80020ada0eec0010571076600088ec83ab000437141d380020ad20e3c001122d0706000896a837b000436f41bb800225c20d3c0010dc9062e000893882ef0004233416f8002251a0b5c0011205059e00088d482a300042c3413f8002259209ec0010b01049e000895c822300042c4410f8936241207cc2d703063322079d0fb01e503dea8b850c81e7228ca6e40f19c1623ca017ca6d002e00bc27a888281cf213c88f86d481c7545431a40dd8532140a068c2811949033658a8004818f0d146af405380a64b6a05dc00124a6289448b40af85aa02a630589e5199101f60008067125101ee0308dfa80ef00046358a950c8e3e12033c059060a085c33b801700ce016c03b827103460b1c1678be7026e002203bc0c700cf085c00b830500ce19dc03d406780b20c1410b8677002e09c403381a1059e01dc7558be701a2002203bc84f0002085c182826b05460a7413881a104e601641258017005e42dc2f08005029201f40308dfb10622a54323886100ed01f603e896680ef000400b802f0d4a029c4b8954312ca3ac446a8683030a20cc30587f5289a05c2033c217060a09c433b8635034e157410a40599a1a016410b83050cee0b3c05d827100ee4a440d08eab00ce00141f983f1088d01de02c80bb042e0c1433b82cf04e202a403b805f2052069a054c2170cee3aac10789d280ef000410b83050cee1b949054059842e0c1433b82cf017609c405480af000219dc02c8077017602a409b85bb01f60b4410b830504d609c400b80a700be016c0fb81ef0346002485b839f09a2033406e861527960dc4221844901c60a7c86283cb092a29c427688d481c7000400b802f014e0ae46568e210d0a29c4415818b128d037630f939b0a7d033611c9366815f19dc0d385db0fb215b485b83ef2ada48a2054c1370b76085c182826b04e24a440d08d25037614fc42790b7088e1784570407b8cae0b1a03bc305042e19dc1678217060a02ec05790b7015219dc00b80fb00f60b1c09b800900ee085c948830504e2068c02f84d106e2000410b830504d609cc4b8867708861124326881b0f3e033465686ed11ae0ae4442897d179d033600b802f014e2524941900880f7085c18280bb015e44cc85b80a90cee00141f783e5058e04dc03387d90b7601ea05dc305042e19dc05d40c7860a19dc00b805f0cb902be0548305042e19dc05780bb859e005c06e40af8002170c4b88305042e09c41358bb104e6179484e896681530c1433b801700ba197433b80a92ada42da054c3050cee2a7410b820f00ba19dc10b87e717a60c14135827100b617b40d38607134606ec29f833124dd029e58980172689024e19f8cbe80fb00042e1897104d609cc84e407b800209ac13881a71a4a070430f86e480eb024c040406780021b945ef40638cd611f2029ca05078a25e46e89103218a47fa028c9750ce6236423080511236085c7838cad01861bb41f78339012e02047e7810f09e101464ba805112de2364046828100c6241c033881b154a27440298067935a0232029c81b154a25d446c8d09067e01444b78063120e014c4b0808d0502104c49e90890b3a26e2031c05312c202341098a0505c225e419f8b4d269d014e000805305c23572029c08d0502092c483804f000211847e88d09098613141a9821b289e) (ReplayFast.packedGroup 6 0x54e26a816b04a229744dc870511120614729874d11220cb4168815304021a840da84950f4509460b5827304a20a241df81d8844b03ec339808d09aa18a412d82170dda144ca158081010628f404b816b02ce07c41458381154a1e7c1128fed08e90e060c2828b0e4a1dcc06d8a5d02a600aa185c36f09910a4e28b82a70afe050e36c814d03ad039e17081d6806b0e0400a866f26b500561c0807b002a0c2c9ad888b124e165449140158702003c03d935b109e164c1088025006a170c2f683f107ce0fb407385670c6a111c058801513fa50841e5834f0a29005600581f10afe04742c9804305ce50840a18495188e206c410882315421d0c4ea872b1a3e0a4c2a180150aa24f9c28f45678afe57e4322881b0aee13de207876e81cf0fc40618446806b15fc08e884f004a00d4783857700163be440d8821147227542298dbd1b3900d642780350b26084427b829d02861a5c5b885670c6a04f40138a83251210cc07383310a29159e10886350a2a0ce40bb8b8482870a7410886a12956090c0a1818d13fa17322a8c59509ff061446944f7a16e15fc012800b03e2311c41088231ab22c5c68f89270b2a34b41c48958870303942a8400f80f60844007862f0cde098c94f848d02121ae41c0806106390e06131929f0b260e04203856d0416068cae58ef12a410e061318109253e0e04186831c8417179410587d887030c742cb88eb126e00ec469420b87c615ba007c59300f6159c27b838106160c14007820b124d098e1c085e505960dbc7898446841701ec27b83810bca082c42c92968417165403d856709ee082c1c085e505ea098c473912f119e00642b5426389ee0e042f285828417164c1c0830b001e16140e0400f84c61b6427f800f041516161c085e50b2a049c2c1c50f0ad515fe0e08595024d15de00389448acf01ec1088567069a2b041c0456789ee1b042b3856a8adf0fd42b695cb19b115ae185838106de039c2b545678a1e1546030854180ce24aa00cc51304220a7c9d7925d003113de03d8211069b0b2c81486d523861e1a18ec4f711ad0c362cb81c080f701ec47b40cd881e1ed203dc07b0b2600940b58457051a005c324881b1042208c54a8a3914da356468f8dfb120a19bc0668efb021e24042d586d90b6223f453a845311f227fc2938dbf0aa1043e22b8403176a15ba066c16b004a01ec2c98457051a192440d8a6d1bf624144118d1f10422c5c6ac80170a82134426b84d31b2a2404201856680f700940b58457051a005c18e89010bb6043c2688d95120a192440d8a6d005e01ec4e982fd0ada143c066410f82d6115c1468d2b063a240408780170bb600940b58457051a14141fb834d120a192440d8a6d005e01ec33b856d0a1e0c3431a434d802e0c74480866f1b2a1b6453a8baf109d043e012849517e2043a18ec16b08ae0a3400b8541004a100c326882110462a546ac8b171a3e0c7477d87f3161e2ed424b817d030a15bc2ca81e5111200c42e486f90f0642ec00f834c8adf1d8c2e48bda863b05ac22b864d1046347c4108b171ab2100c26b84d3063a159e9718a1b0dee1c343c483c117fa007c7cd43c1893215da18ec4d309ae05ac22b864d1046347c201857d03cb16640f2412388ae100c587846b0a19005e47b816b002e27544108b1a802f005c4108b1b02d5005e4e4801711e9039636c866f02460394427401782d6005c18e83c10b022414323881b14da159a063c497018d0f060b588ff11fa04744808d5b040640ec65e837317510c761e0816a802f005c47a406f8ba6287a02cc18f00dd005e2b7816b023a00942c08905002e01642bf88f30b3e043c2b48e5b103620644118a6d1352347c67882d71112093c17b831d1122134c28345818db205322bfc16b002e05ac48280250cda043c036456f82d6240447f8025051a23dc22b864d1042208c6ac8b171a3e356c1c4c40308ae40dc2fd838906c615bc26b870d0df615f434881851fae519a2bec50d235215da1c4c403206e115c1c483831fae2c44587850d0af3135c2698577893a00aa2b9c6910a1915be201850b1df61a422b4d17f02d509f64bf81c704fa076200cc50f0031159e03d80248ac315d40d088628abf047498841f59aea07d4084454d8cda28da23bc0a70a9903e625880f884c71b6423b425f8cda098a0dbc25f036d0e962cb83a486d717941b5447faa7611fa232c51108c913363398e2a88d311a426644f188d219ea264c46909e1131e23484c8801311a4004449188d2131a1cec46907390e7e234839e823711a408d402189220082245c48b0041123e24780208abb44140104115822a0082085c10b00410e661cc8020897312e401044bd897a0082260c4c10041041e083802089031204010410d821a0082089c113004112ee25d8020872f0e5c01044bf897e0082273c4e70041138e27180208ab319c401041218cf20082043c5970bea19f42e280a7080617ec09080250092150411c87fd145a1ab426d8a1d010e47ba16cc67d014e0b622a9c51306da476a2a8c14d0efd153645681ba8a7319f4a1d42618cca0982032c66b00c914c622c8ce48a4b19a435d43c380be0f0a291d5f90a61140e81093ee8a030974a6140ad8cce02b227fc6d90e8910d6234843484ef19ac13b44f98cca21da1b3c28b06cd13de78a81ba89db11846ed44eb84ba)))) (q (q (ReplayFast.packedGroup 6 0x1a840eb923b06aa227c219813f1f3e322c03c8a21283907860dd812701230adc0eb408f8052049c20986a50b2619f4186859f037a0f5424a867f09621c0437e8717011e033c0c281f103c205ac2bb85c1027e507413d8b3703b202440c541e1819e07c4145818b044606143ab8aa51a3e1dcc7bc83671119023e209812702ce17340b581e1027e07dc41f8753011e08a20f0c1670d4a19f40de889f0ada3ccc9c281e1008a02847e843d58b3e0c3401481270826164c1ea81670b9a05ac13a8cf9106220ac3a98a2d0b9e07640fb813f0a1e227c243811f0b7a08a20fbc897180e0be40fb45cf8cd24b422e6c6a50cfa06f41228577027e0d7c54081c704f609f44ec43d58d4a19f40de859f0b2e0c340148127082619a42c981850b5208ac10f8577027e17041ea82d703ae062c04881d90b0f15ec2c340918b3e1c0438b801d01221ca439185cb93aa28b400845c1819e02ec14a8b3703b10f56352867d037a15dc09f818507aa50722bbc3f50aed0f56352827b166e076417d82f9030a19a46648cf10d5220d468f83d4845706140b582750516332411584db09b2021401545a9819e07c21eac1850b5214342838f4907aa22e4386801d10621c743938dd68b5320f44218a6d1a3e22e428345a1803a02fa2bbcf33113e15b42bb459b85a20b5487681ba8b170b4c01843a78b260e841d683b3074e167c0dd867324761a8425d84d50a123efc23a41ef83de2e022c4c8bd112d161e0c88aef12fa14fa2c2c1150101160e15b82e12b9106c6093816b03220a740d843f180ce391c4c190b7281e0fc46c8457fa47643b2011c7ad004514ce1aa93f50a6615de0c987d28adf19dc051863512fa34222b5c5990df900c601887f70b51151620285048a2f23a487d41698ada05a2248c67309220482141cd970506362a1c8c38d09150a9e08a85110c690a4e33480da82d33a3409f40db88222a3c44840298a2e0a9c0eb802908260a4c0468669072204fc11c835f0ad60bd413d82f905f6085c2a281672bf2036c445816a81b706149bd828b01121c9441e80db143a05a405c454582123bb40b582731f9a15122b5c293011a0e449a9813e87af135420788b6872300a414983d70796125c207808d09aa19a42b587a914721df43e5847507221c4a2b5c45303150f5e28b82a703ae0a4c2c9851d07ae0bd4339815f04f514763398ca7042618d426084bf0a26011408a93e487af145c2bf8029054e075c3398293011a16742c9816b07ae1dd441f82510a3a12542b3816717ee394a134c2170fe20c040d181dd04d1159e12d80ed07020c040af425182d619a43578a8f08f2170c34886fd04a242ba28ec62906f911e6334841111621aba1f3c0ed07020c042ef80f520690f5e8d7818a8797112c0c543bf8826059c1dcc2b9016231421c0c4e709c60012147c273051e3bb40b3437d9482062a196c6350a260064a1582b8809719cc0eb40298a2e0a9c0b782930afe164c014804b03ad0cae2308447185e3e7a185c48b1a160082112cf2f1b86326c247404b8ab212ec35082d1194e48ec0258167097611847e8842d02a70d3c04b404b82d6156404680cf02a60bd413d8063107e1d4c112804b0471018e25d855902be04fc0318c06844b31ac2ac815f040304fc1af854482bf1bb413380f50a26138c08a851c82a705ac1458185019e12ec2ac808d0cd2394ca0e87750ee204fc3a98a2d00961ac4031c4d1060e123c1dc8f9f0865012e12d80fd10de01742b081d8806f05ac18b89b8805300a428b82a703ae19cc149808d09aa19a42ce8593006e0f3407e86ad107e1d4c0258495093a1a84653870305a205ac38c822304520a2c047404b8cd21354356883d0f3e0e44025847900c6060c55e40fd8472096c37682a50a2603d405bca9d0009018e26a866924ce0fe40c540378052075c149808d09aa145c153859d0b2a164c01b813f0472301c42188451a3e1bcc03187130d221354603883f18d619a4933906d080a1e843c28365103d018e3398495093a1a84653870511120b440b5874d11220bec0be83d706560a2410040378a2e0a9c0eb86730526023426a86690afe16742ca8593006e02dc03182f504f6085c07e87130f961f243cf8a2d0d5a18a44d740fd889207c407dc21702a5018e0c1808d09aa1acc41f8843108a156c68f87130a12112407d86e90f4a018c20240fb811a13540a480fd02be02c4220830b088502de2c9803709aa222444882fb02fa1acc41f88430ab6347c38987a30a12018e1be851e806f19cc26a8495093a1a84653888905a222440a482fb02fa3c7c359825117c900a628b82a702de075c3398293011a1354334857f0b3a164c2e185d506be163407d82250052018c23c8629092a127435886a1194e222442282d104a2224437983d6805319cc26a85930f7a1e7c37987cb107a2c740e386ed0a26062c014870311121c7c448817d02be02dc22c8713092a1a8465382d104a20ca2014d42b023e1274389844903e209bc04b8029006d08962c6808d0baa135433482f505f609ec45882170dfa127423c879f0f961c4c22481f102a7262c06189850dd903ee2c68293011a0d7c2ea85c30a2e0a9c0eb86730cd215fc2ce859501f6054c17a8cef04f5054e07d8673011a13540b78593044a1ac441f8843108a1c9c3a98d1f0de6054c65393e513f9) (q (ReplayFast.packedGroup 6 0x7b205bc6770bc6178436080b68627049c0ca807c845732b49a68f06832b0d2c69d4143806202340ca8143037506560148031011a052c0ca802502de125c207813f0cda049c1ca831303161344225822b038e0a8464c8b632a1a1f24530439582d619f4018808d004a052c014812700fa05bc24b840f027e19b42c982a10e7632cc3ce82d105ae075c5718213072a064494c853f2bf2264a1cac1c702de125c207866d04fa1a5417b888d03921d2a189c02502de103c09f857b0456071c13e81d70d2a19dc17a89a2845719f403e41958cfa00940b7866d05aa32cc03e82a0829700a4093850f006202342c9822b029615b479984070bb61f6401f83e31de100fe01f861f037206520a5c029024e00c4046830d03760c4c0a5834d842e075a1a3c26306990cce6278572862700c4046830d03760704115816b0052049c2c98313062e075c2b8850f0cde14dc03c802503160ccc35089fd167e0f141b58045247a215a199c2d124760d541a8816f0436088c24b81ef229e1d5a189c22b0626071c018808d061a06ec3378029024e143c2c9818b0666075c10686a1058b377c91d425788160e7c12b420d899a009426284c30d2e39941b58353247a0e741628d17001205b4106433383b207040b5802502de0a3c24b84030b3207fc19982f7068e17244018c4e868f1664348888d072a0b4c2b5433383fe125c2018333217617243488fd90a190cce24b840f1002201c37a8d1f2ade30cc627802a845700a40938031011a164c10f800f034a08ac10981d684170eec1ce41a587ea143c2b684070bb606941058eb2845700c40468029024e0c340dd814b8cde2e02062c2f51116075a018c03103ad018e287856d248614da018c0290062049c115816b04262e0401481270456164c062850f0ada14dc031816f0cd219cc09081bb09aa052a147c3cb02dd052e24b840f067e062c225841b0f5228e437a877d0f96294445090090a0e1cbc0a541558ce60b846538f5f109a04e426340c5806205ac1098029024e08ac1868423037500c603186a50052049c2c981d700620c340e08057037607ec06281d50451031624a816f0cd2103c26a818b089632043e687cb0f921bd43cf8a2d2ade402423a86b302aa0722018c029024e1a940eb821f018a0764115850f00c605bc334856d162a00c412d8217054a0a3c72381bb09560c9e13a8be0806308ac01481270ada143c03180c503ae05bc018840f02420b1c167c553108e139c52a4031824e15b4287803109a213544238121058f086c31a40318cd23afc43e873d0f921ea4093856d043e0764287816f0cd21ab435885c30b1a1fe439d818b058e1e74225956f00622dec23a816707ce0c4c1e940318bea12ac01842c7824e164c1d093ce818b00a4093822b0a1e1a942c98571018a0c340dd853703aa012c58540df83423e32062c22b0052049c2c983f502d615c42878063018a037c5c881c70aca06e40cd8fb30375037e0fe812707ea05ac35285c30bba183c163825b038e09ec18b8dad108a1bcc06f832703760b4434e86a30922075a163c1d7054a50b2062c5930052049c031822b0ae2143c16385c31e3e14dc16781a1130e0cc408c80c504e2280c0eb42cf824e164c1fa86690d4a071c13d83171dc90b1e2b8850f0c3e14dc1e787d88457018c0b786a50052049c2c9823906be0eb41ea81d700b206ec0de830d0b3e12ac2bd822b040e189430e82c707ee07e41688ccd170633c426c827b106a1a441a38d1f2bf21432115c16f0d4a08e41af812707aa01640dd84ab024219a419982d117060bd413d821724320b3c0b395f92a66349c11543338d4a0ccc5c182f5193a09ea199c12704ea084c0c894ab10210b1e2bd81210c4a17cc30e81f9058a0b1c08686331682121a02cc6a5045207542bd839b0702081c1eb8333098212fc34b805900890cce09090ed004248ec19983b70436187c0fc82ce87af120408a90ed0a22579c91d439b8af604841cd810d022a14441998537090e0f14245439b8af6123c19184c1097e0ccc1cd9125008a0f8410485ae87ab04fc1eb816e875b0d7c09f806302de19a4014812703ae04c41eb8121042e1bb42888d8b022a07dc24784e3054a0b3a0fbc1210dda144408a82171a1e02041b3823b03ee3942098c6a504f604c21b3c121042e0a9c166422982422cd434e81f7897e48ea098c1c704fa3b92047c51106a614da03cc50f0ae257ea031c029011e06ec0318079027e012c0fb883f0ebe059c093813103ae078623086ed01864b9a098c1d70d4a09ec0e381bb024e0adc18b8e6280f3023c0dd8029024e1a942c9850f03ae133433981d50ada556c29b4063811e06ec014812700c602440b5406380f20614067808f03761a9401481270b26087c0f081d70ce608a41b38e5305ea09ec0318217108a0e9c0188085169604c21d3c673074228d21b3c08f0376075c3398029024e01e40f081c1030a19a42c9858b0b360eb41d389fd097618a426a926706be143c2b6955b163108a60148127011e06ec0f08185019e1dd43bc87531a3e08a42c581f12351018e35282f504f610a409f8c0d0976018c2bf42298516088a0f0c6a50bea075426681d680f3023c0dd86a50b26125403c81fb03ad01e6014808f03c205ac1d981bb024e164c2fa858b006205ac1458495030a033c08f849d0ab2) (ReplayFast.packedGroup 6 0xa40c583e30de207fc0ec818d03ae084c88c8a3d19b90c1e96d80e7024a02340b38bcb03820094336866f0052024409386a103160f8c14a85c305fe18d410995150ff20db418393ad02210c1e427926f1dd21b5217fc751147a10ca14ac66d17b61ffc403870b1a3e14c4886423f8382062c0f884031c3e2f6a092c1250382071c17c825d1b5e20fc3af8023049d049609284bb038e2c7441f855b012200a4093823f13da281211fc1c7024a12ec58e88431a3e135424a812b82ce06140f88506824b04ac048802300964b6c0e382f904ba04948ca8b1d112e0c1c247813f0a9611047f2832b086504ae02581c705f2097426891950122008c092c8450de620fc2ad8029024e4b6c0b3818506520b4435089bf014a0712021cd830cde0bfc09582b7014a29dca1086a106aa2f22020c5ab1b06508417f812b0d420104021823f168d008e09284c30896008c14a83970cde0844936812b043e00d40f88bf50ae70a64467454791b211d626a855e872f0e5c0118295117604942618041089619cc17086cb096e1a7a1cbc023052a0a644634295824a130c96d41df84e621ca0edc027027a077c0ed819d16e10496011844b042209cc6dd8ccb048609040528045031a22ea011c44b004604920efc027027a077a011c02302ce0a540ec8d270322555c88b80a51d3236ea092c39703b2440c2258125179619bc0128211068e19b41f14397889606b414a81671cf621c466541258896084413984750ab218d41cb81d9024a0b0414a80c302cd0e5e25d855908960844139854705c236ec1cb84331fca0d3ca15848b04da06741c0439786160e5c87d45478896084413982430d3e1a84284c0a5096f26fc0ea44758896084423a80a503ae19cc17090fb1ebe1246034800888eb084413993b90486079c1708dbb05d227f42178433069e1d84a1592c10236020222cc2e717a9112e05d82730896479c13980bb03ae112e170904c88530a045b544238cd61354a49440b8e26135c44843f1804a07c4326881b1542101c1f8931b12b5101e499800b0a310fc61f889590b2a42221f8c1f10c9a208458b88231a3e35641f3c5c507110f8e0e08029027e059c0c585c517b61ffc403870b1a3e14c47434231846256221f0cc0d01190f6e25b87030f810f5625d85590d4a04740ea869f05a20f4c26886b107b6430c146844f1ed638f21e9c5590d361a7c0f5848b091e279ca2d43998702122c1cc8256879f15ec9a443b7947e3542186c50f06190ebea68843e86b70d6c0dd43ad8c620084245816d1b490e7e2878d4c872b13442454385891e3cbc0104383811e095a1bac6ad184614121b1cdc701790d6e2078c85089a125c5ae434d89562bfa19ec13f010e062a19bc5e72a750cd66088a2717b50cce0868020864f029c0dd83af29250c4e65381d6861b391c0eb42c3916e04fa12bc121022a123a10cc56d0a1e2e443ec9167079e187a0fec2a5153906c614f95bc835720c441f8588835315b4aa78f32829b144c1b6833c829705142b68f33109a54d209ac3371f7102de19f8d42815356ac0b540298052062a018c11906b652ba014c0a9061a06ec01481270062023405b814b038216640128593029a201c68f81a9035608ac09a8151011d06ae201859902ce07c40c281ab003506a60a5813f015207042c98029024e00c4046830d0376166405b814d100231aca5e81c6829b04fc0e085c521760dd40ec814d03620b0c0d484611e0206649ff89fc83530704201813f004a059c0f88185035232f43f58d1f0a1a06ae2bc850a835319bc0fe81a9004a0d840eb81ab031e27f4350843324760b94645900724d6095a0d5c8e9043206ac65c805f04ae48ea0d4cd83032206a421642c38b8a42ec0ec866f004a0cfc1a982c306c21c44189816b21f60bfa189c02706a607f4337821f03a6075c10d926d279614b40ef42c3838e07642018cbd0fd61fb45098d1f0de60e0c1c281f108b22c4400f82450df21bec0b583171112127452e850905ee134c38641b1827e07042e2814d217607642018135036207c419f835306260d845cd8cbc836304fc0e085c52176076433781b10c66144468792e7062610dc161414d827e07042e290bb03b219bc150814d06c20c4c288835303610c4e08c942b2522213c223414d827e07042e290bb03b20a8409a81f108060534189833f07061e34505854686270a8433781b10c660b0e1f881d6836314f4723818f13fa1a841758432829b213c1a6926d1a1e4a4209ac2c31e0d02de0a5813f015207042e28599005200c40468025024e05bc20784970316100c22580b7019e053406181351472107404181b10f9a1f3c3c88d59217607641618d2702d6111cab783611f221c020d8c4970896100c2cc8332826b100c3e587ff189e04d20a6c16f0896100c09f8497081e19b4150833519561f2c1b18572816f00940e0866d02ce100c012816f092e103c00d933d0f9a076437a8739209206c415040a98062023401480a9028502be50283532a2a1184502912b078a11a409c80748153009409381950376126c33683130152075c2308677015e086ca2792e70c6902be470816b04ea0c5c5f040a9804a06540dd849b02ce02ec2d481d701522384193816a815300940b381d70cee05340c280bb0936086c05b80af02d643ec1a582d101510d2e12182470322))) (q (ReplayFast.packedGroup 6 0x347c2ab8efb0cd62bdc29288c501cf4aa437e405f89aa00d2021c6ed04ce144c18083032856486c22340358ce60024209867d097600f42688035120e02341f2805108b62dd444281851046347c0218fd3025e276a01ac0090ce612ec01e838109c6134433e8035031605ac09380fd0052017c41f88430ab61c9c68f80f303e2039c0b340f3897627b478040e788260a2c0c2850b01c603847e9804281c70dfc28c405f8cd21ab4358835f05ea038c13d40358cd200d2021c50707560f6a01ac6730976010c22481f1085e00d421640438ce612ec02184331fca113c1c2833303aa26fc02f40438ce6002425d803d09a20e0407980e6806b0284021803481e7020c004828d1599039e14688f708ae524c2af94d705ea341c071c0f50dd900f601e848f091611847cf8fe5086501a677d89b880bf43c408a404b874e0bc437e404382a648ea010c4331fca008201ecfe70915008e0a08137002b0e142194009801236ec26192db001236ec261804b05c200f4011821f0086084402f866f179600541a3863503e2192441088231ab21cac1f8833f0866020c175823b03b60b040588a3b00d1017e004805f004607c401e8649152a0b8408e80f3125902761fc84d30a15017e00482e10086008c01e81f10c9220844ea82d1013a0bd48838dbb0422156431a84c30096017c07a843307023f94245409d904a1bcca30832880bb48444b7404380862f2c0048dbb0986012c170803d1246249c0f88e36808700241709021266e0b4401e8023008607c43268547103228b452c86271279010e011803d00120b846dd84c300964cdc021831105d20b442ac805d00be10cc7f28385069e0eb4245855d05e60e0478f82071369017e11a8a9a80bb07c43248819145a4cdc02e893d0c4e236202ed021171227e2006c00d085d010e02481f100be193451783d480830bd44459336806b1a7c25b86a0801b15641858225085900260068d830986125401e8023008219bc5e58009140a118419f915106b20cc431a843f04261344323881b10462a8468f8407196e249a004c00d1b0601045e58495007a008c10f81f10c9a208c68f8009006a2fd4467893317fa256a004c009001a07c40208bcb092a00f40118043123a231c32688231a3e006c2018926801300f4011800d1b0601045e589fd092a087c0418427001200d499381f10c9a208c39588211ab20174034ce8f1192100c469405d910a3d5c51d40098082003421390e3007a008c6c18bcb03e219344118d1f1042275433784c30976125408e80091c5e0d8402e8927123a32f4201801b11a1017651e805d01c5002633784c5097643ec7af888b06120022020c00d1b06130c26289fd097600f40118069199628141ac809d0082191a04ec673042612449f24069804600340f8803d1b0627f404e864d103228b410884c5097612540a786731c8e4f9403480e703fd053e0f8892d2042208c68f8819145a047426a8f49123a04f677d81118d22141a073c2110ce6391c9f2835d00d2144c4d082f50602486c22384d114b2044204ec00d097600f4011809d0086039a02ec14d073a01741f58d848087360c261804313f90276011803d001a12ec073809d0019044644288d880bf0124326866b103228b426a85008087084c9fa818d05e5003601e8023001a19bc5e580430d42164c02f8211199607c432688231a3e18d43a8843302222fd417f41118b26332c0f882110c6a1344041864d10461cac66590fb06722fd422388cf2a2e501a02fc00d0cde1a845e58043007a0474011821500be0cfc119405f8b264b6c0f8864d103226a44108d59023a10cc216814f047a04f417384d100be249c34485c30575017e013805f0c6a08dc118405f804e044402f805b1b22478c22342e783e219344118d1f05ce0bfe499895b2a2e2c3a173c1f117e908f601290fb029a0ef41ce93bd2051085600680430cde2f2c56886a104264b6c31a802705fe1d4409e843305ce044454682148223044411e920085cf009402d82cd03ff002428a411190d24342048c3731319003601e8023001a332c04886730222012446c893d03fe555c2df41ff927a332c46c81f112c207fc04182b7974210ca0ffc64d10461cac4b0818508ba038446f84fd12d24c6c1bb87b0824b135428141118122156401e8023001a19cc66581f10c9a2a54665811d01e7231c2a6891c81230034108869f0d421c54048400d807a4b6c011800d0ce61564073c1f10c92010640c8a2d125a4cdc52c400d807a4b6c00681f1023a008c34f86a103aa164c04889bf0b621844303833f1fca0d643fc80e700824cdc3248819145a140c52c83948083010419940e792c22fac4b4404189aa19ac2aa8f18801b07c401e8023056e003499b81d5008218bc2ac8d3f0c9a1f4417140918a1210ca01ec0f3005200f424a89fd05ce4c9c66581d902ce02440e081ff0de2062a048c0f3005200f424a84bb13fa0b9c6c181271996059c0c28bcb011a13540f885071afa1f32025cdbb05c216d41aa84ef179210ca01ec0e7007a03cc0258d0d03ad012e0ea804b0d3d00f6073809101e6084418985b3137e0294123803d048503ce092808d179600a4048830713fa0cac0518459038207640ff81c7031604445ec880118d652f409f84610aa603ca195c167060e27f424a8125011a2f2c0e080250cda) (q (ReplayFast.packedGroup 6 0x12ec005800d0b561a8408e8819145a0144268850280a3123c24581370ed228ca01fc00900160a34006803f025a19f402886730b5602144428495021d0216011812d12d20024146803f0222191c4118d1f127a115c33e80510e5620844ea881b023a006e26b8185013a4604446846b003615241fe837b01c2021437e412d80120a343238819145a04b46068110825b044426a866b0012002c1468023023a24d422b86491032208c5168d1f08221ab40968efb1c8e14442ea822b11a24aa4788412d92d2533459041118ce600fc005800d0b56002414684bb021f43b491d83550f6500fe00488f50ce6002c0048569004623fc1468e3d29ae241c08e864d104220644ea8a2d0a861abc35683611a0e1344a0786ec80470024005800d0b56227c7d980fd004615b4287828d023a24b41f4866b09aa192440c8a2d0d5a170c2b285631da600fa07ec00b0ada16ac047867304f1008e2b685ab113e143c2ac84bb0d42008c6d0400d80120a34005804903aa133481089270b8e108ca4984bb09a20f4a005c00b001a075a07bc66f0db236542ed85751582213c079c2072b01003607b80f300120a34005800d023a2494323882113aa0394a5040f780160024079828d001a01ec07b864681f7060c7ee40f7904227544848925297a19bc49386d9142227fa079c0090016003407b80f3124503de0058009001a19bc034828d00f61b6453a85db13fe2b0422f830f05a22784038846306b210247b58527175d03ce146807b219611240b04069868e0b2c13181190daa0db43bb84468017002c0c5800d083e0704093802900d204fc2e28ca080d3002c006841f0382049c0c58de103b200a407981f100d103ce230802d0bce067c2318c2b012e2ef429d842e80d3062c201802502ce061414a85c90a361f7c68f8bfd025a142a005c009051a003420f864710362a8403480f308ae002c28d4069801a107c004828d0c8e01a44118d1f10422c5c6ac8025126625644ad8d2d071103ce004828d001a01ec079846102c103ce006841f022201a4006841f00120a3407983f101ee0d0c32388231a3e20846ac8a95004a100c08784d109ae134c07d90b681ef01a4006841f12c6234c27f80f300120a3432388231a3e1cac41089d507e20cfc07b84d1110a142c24a837f22a610ca07bc305023a42dc07e85c30866150c24a88b281e7003420f81110012003403d828d083e03ca034c009051a003420f86471046347c40d8aa500f60094034893312b603dc2308ddb09a2322424a90d281ef24cc22b895b0806545c17f80f7013a04b626b83c080d30024146800d00d2107c323881b1542115c68e893680d300343378069042e0d1a034c009001a01ec146841f0c8e208c68f8025025a11846ed84d100d224dc0718f4f092a0cfc7804069819e191c40d8aa51046347c2098068825b03cc088ce37126d03ce0128e3701e5043e2ca810e81f7170c19a85510af903ce323881b154a208c68f811d122a13fc469809d1cda0bdc4468227263602142d140e38a0e141462784010d2100d64118d1f030a02cc95481cf0a15003601a892d006a075c01a891d0012003414684d5023a115c3248819104628b468f805f9df619ac35685250baa1bf4348849d0a0d00f61f48648801b00d40eb8009006a156425d803d00be0024146811d0702134425d9021001a112421c84370c92206451685030d621ab417a85c31091017e01a81d7001200d42ac84bb007a134425d9021001a39f42248461006f20fc54a9462806b00dc046867d00a2116c01a893d030a00244838b751046347c04e88250de61cac02485f512c20f9402f80e3110a4aa477d84950e0a22243a68bf50b2643b41688e53237a22440ac81b481c7092c046845b16ea2094379896109ae02cc0b88a5d005502ce24c941080bf023422d8b75103624f40c288231a3e027440c89a9154a047448d805f025a1054454405f8cda023408e845b16ea206448d8b63127a06144118d1f013a11cc235801b07fa39b42068889010a0ab201bc0350ce60024209805f0316049c01480b3019e118401b86ed1e0e262c1f7833903fa132201bc1c7163a20fc4208753006e0d0c1c783fd09320ed2059c03500be13540148127001205ac0c5867303e2059c145818501f602cc079883f1086156c3938d1f0a0e142c24a80e301c2020c0e240f38052303409f80432ada13242b080f28167061414584d50cd6071c58e8a5f016620fc42187531a3e3de4446812c81f700a402b823e81e7059c0b581d9003a146c3f0874725d9017e004828d00be2fcc41f405f81e6118402f811d006a19ac33986b105ea04443768f07131603ec9724111823a00d4335805f0d62002414680f3019e104c683855708ae304440d8823154a347c03440f380be0024146811d006a19ac33981f10c9220644118a2d1a3e1ac417a80f3028233bc7cf816d09920f34088811d1192149460e8885030a1e8424c912c8223002414681f10c92208c68f8efb0222085c335811d00120a340f88649103228b435882f5085e04bc21c826b04e206840ee41418ce6002401a805f0cd60a340f88649103228b408e86ad0d620bd407988231a3e099c2ea946f1df603f40978111892a0442097c11d0cd600241468649103228b435682b7264903f610b8673207903ce14681f10c92208c08e8819145a) (ReplayFast.packedGroup 6 0x247c0218147903226a48be80b10572033c05a401f800e04bc00480070ab204dc48f844d0b8622c437b814705320a0414b827d0176007c2ba87210852242c1b08821068a1e4a0a3c8911162002448f8a91104a1bcc4118d1f103628e4550844d000e05062fa80338f422f0444e86fd00661a442028329068a40c209ec89718da20fc1b08a95138e2f5a09bc211065904be2ac851d05c200344df410189521004858405d81da0ee44674059a0121cb403240338d222274286400783aa001c0e08059047204fc019805d107e31ac4d9405d87c203f40eb4059800e012402b80591082356401481c117b6062a02cc0330092001c02b830d004500ce024800700ae00240b781c1024e346c0c5402384b609ec6d6400780123be4411872b103228b441089d5000e0124011946b023a0754004803300b2156407e9021296213ac49284d1197a0d84a0784471a6a02c4061852280b319ac148403392c6249c60680fc800f002477c8819145a206c38580490046017402c804900460174a358819145a001c2268d63089a2064516882113aa206c08e86691b5a104454388910dd21e6c44e878b2162100c019895906ca32f2019c70b154200cc5d4400780460024a1a82bd000d008e00480231df100fe608892e804704bc08080232042047402480091036208440c8aa51ab228b42088a87111a247c2e38c1d09d6135401f855911be365c14b8c2911ea3ce42b5412f8046249a080c0230012247c4bd80090046249c48f844d242e01243858059a0422a1c08e85c71b5e016427582f5051a0a6408488c680b3408420888910f36307426a8923046600ceab08e26804707543398059166a143c3d380230d3a48ec1e2804e8047075402c87a7166a125433980490012164c53b8033098204046bb840f051a192440d8a390836208c68f8819145a1e7c5528049023a120c6c4840f0092240426a90c90752085c0114101928a384419a892e80b304740ea8049001204dc087828d000e04bc1018a9110322a54516813d092a01644ad8669183a16642088a8709aa1c1c3488f670e660b4c04581010e1d0166548881b0b2a016209ec1fb026f00242c9812f9aee01245fa895b1e8204b619a89328223047401c4007800e2512087c67305c21a7207ecb350452130453b40f78cda1e52071c40f094654e2070c2d30445037e228890a81af114432640c58cd23c62042c0c51b5901e629286fc80ef0b84aab405d9042275402e4059805204744ad866900710146a7081d8809f0e7c618403f8a1e15c4927942d03f2037a01ec5591701001e0038941051a3292011c96f0cd2537c35788b11e721bf2005c00b1121006e3318f5e801b04347af400b9e722222004c00d03ae006c012800d0cda00a40c5800b032a07043378009004604fc2e283e317b620040f08317054201da011c00b001a006c0ca866f0012008c01e86b7041900f6337803d0a1e0b14876403d8ae2556c1cf40238016008c00dc00d03ae003404686690052002c26681d50b5603f411c813f06be006c606883f107a31ac3858591071a00f4006813f001205ac00581d913ae150c0e38361195a1f740ee8d8a807b0034046800b099a075407e835f005204fc33485ab0036303441e870b0b22210c68f84d5047200240b5857b011e00f4115816703e20614283846f116d00f60468c0d107e1d7c13d8e9b038d006e005800d027e19cc004816b0976016487681d924760b941aa89d708663c040e3900703ba0b04376400d803600240068025051a00fc01e86471042208c6ac8b171a3e24941f3891c807b003400d803f001600f4493866f0db24f7469d909b13fa130c0f381e3081223a431083710bc6213c0028dcf226100fe01f801b009e24740068c111046347c4108d590806115c00d80250016014424a89fd189e3224286807909ae07944d288de80a3206c5528009001a01ec337828d01ad013e005800d007e006c3378069124e1b6407b865a807f002c287801b00120034337926d007a01a410e891d0b260cd497185c311be16dc4fe8a770cde0cdc23f884f243635ac36a809b00fe05940a3403d801616ac493801b8012002c146800d007a00fc20f807b004a047400d8935126e4884410882313aa1cac68f8051197a12542618361009e11240f8916d0e220e743ee404f804a038c65e836109a2135c21f844708c202c44648185174e551200dc00b00120a34006807b007a00fc22b864900a2125420f88211ab2208c68f8b17004a02141f3849500f6115c32488231a3e1cac41089d51036107c3378025023a013c1a98425043618d4973944f11a6006c442404f88ae192441089d5023a01bc4118d1f004a04f420f807b004a115c32488231a3e1cac41089d51036047400d88d3009e3422042c4570c92208c68f88191352009408e8963080632245fe8c4f0a1a134426b88d103ca1184782822f0882244c19080b103110146337810e807f107c03d803f023a24d46168936807f1334349807b0cde115c324881b154a2f341a98529058d00f60068009051a002c01e800d0046002a01ec41f00f619bc35b8e6506a608343d940238cde16d401286b71cca0d4c1b5839d0299003601f8023001a24b4004828d00a2206401e4051823a28b4092400d807e002c004828d00a20034496405189761924224900103e10036011803f0ab2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c168892d21da130425f84870aa62cfa020c07f00820a34324882113aa047404f8b8f1225027e3248819135228b408e82f917323a6c47f404180fe19a40258141103228b478c807f00823044249404180fe001c2fa809f1226010444b409f904a1bcc40c89a909b6136408e82f9050211e43a48899209e0614132407f8cd21564003801f0b563ecc2b6850f1a86027c1468649103228b401e8e431b86018c26884e707020d5c73e8f1f2a760f5c6a340638a1e15642d5848b0646130425f807f090e018a04fc0070b5615b402cc3f5022e00f2025c0590012252c00f809f1c12250c025828d123e192440c8a2d286a301c17a84d11c8e14446878ecf03ee095a025c669023a03b402586ac81db156426880b99a6a119468782b8813f00242ac850f0dda247a02cc009129619a408e801f000e243417c82810c922064516943515ee10444fc8a8f0ada13442e18707007a1fe438f9515028d007e00f8059001205bc0938497081e0df2042c40f011a1354334825b04f6108202cc01f011a027c1af813f0472049c0038009028605bc02c824b010a05ac05c816701da134460b8c068173132c26c84db01120a2c383871f044e02e455c4085803e023404f835f0472021441f8c6b040101660468669000e09ec0e38023026220fc3af80f500b23a6c0b5405980b2075a07ac1c701763b92076c0c3088e0d8483e818a810b0214046409f8012007c0b783cb0ab2007c00380090286027c07680f503ae010c27182a502bd03d60b5816f0c520234093827b062e03d48ca883f0ab60abc29040f5838e09ec0b78629024e023426884d909b603d406782af0a421f5c4d4889881eb05bc1df82b90e4602c44d48188813f156400f80070012050c0b7808d025e097409b809f0e4a03d42b381d681eb05ac1df84e30702075c15280f504d1027e093816f1542027a09bc559024e05bc09b8161042218d427184e70a260064038942b02ce29240ec818b055e05dc5bc84430fbe0d845098fac825f053c2ac801f024e001c004816f011a03b40979141107a465409e81d6829f156400f808d09a2054c0a7825c82a7007c2688559024e00240b7800701da04bc0a7c04303ad04be046866904f633ac5b18773107a1ea475d825081db007c003812f03ad027e5bc818a80bf05640fa838080b3084c17082a9273a497c120809f097e42aa01fc76b0e0a4b3a00fc009003e00ce4a58961115e24f200fc0590012007c019866b007e103c08e844d15223afc02ec497081e19ac35686b10906175418f80650a0e1cc43e687cb0dea1e7c20e8d4520110166019866b023a007c40c8a2d0d5a206c3cf8a390012120c02e8941092e113420785d500b2107202ec033003e04743358819145a1ab440d879f000e17d429285d50f42017412f88231a3e206c51c8497089a114c2a2405d903228b408e88231a3e00246bb805f125d00ce02e801f001200cc642805d003e206451680ed180e2562076c009003e0174019844d1046347c74a8819145a206c550811d0cd21ab420888b101d900ce4a18c07107e2a54019405d8ab2007c02e814f0cd2054c0b880dd1522233c14680191a6905c600f805d029e19a40a98559023a20645169195027a248a0a9d4f31bd224420a7c05d0ab2007c0a7815301ba3044548828d042218d400c88c882a7007c02e814f103228b42ac801f023a19a48ca86ad05ea170c0a98381034603d4231904b19fd05862ac8211026e18d407a8380829f050440c8a2d0cd22bdc457890a80bb007c08e80090cd20174486814f107e2a5406e8c1b119609bc471414f801219a42ac86b1123e04f617a815e80bb2bdc025c83f152a00fa00fc4d5003d00ce6bb8bd6803f007c004804b051a04f4548882113aa00cca448d1112b100ce00480070bea007c025828d09b2136c09e805d00662a4440c8a2d023a36b484e82f51522206c552892511fe085c79c83a71e2100ce14684db09b21aac5488819145a04744588033052501765488819145a01744ac81119732244202eca91103601740b086a70222341a09ec28d1286382484e404b803e0024268804b000e17d42ac814f02e204f417a888b0212249446381838532427209ec11d1b5a04f441f8a95182224d20b8c04102c3047471d816082cb0134348874d04c905862268bd729ce244a0a7c4db09b21344a4486ab00ba08440a7863482b3030c4c7414f8ba222c44488033053223440619163088d00ce226803315210176355844d09b613642e888b11226224414094e70067206c4118825154228e468f86f30065012e4a194db0279007e2ac84d1023a002400f894100960a345488819145a01746d6892305f2010c488405d92822a44411872b11fa136c26c84d10d5600040a7805d1245053e54888191352047444c89108097001c0978922803f136c26c855909a2007c0a7804b02a60a345488819145a04746d6888d051a2a4440d8aa51542341c79c80ed97821bf2025c11d001223e401f86691032208c516872b0d5e247c17a82f90e0e2234486871f01da085c46595f90095053e2ac8007001204bc09b9021105e13aa0a0c4291521007e26d84d90ab2134400380090d56007c146814f1522206451686ab09b6136408e88b102820a4a0a9c0432895050654888250de6208c68f881b14722a842268140829f0474383871f007e) (ReplayFast.packedGroup 6 0xa484c81be80ef001c03e4039851a00e447c8d7700ed00e6146800700ba35dc01c895f265202d432440399aee192440d8a6d23f235dc324881b0152047401c40b586f2206a054c00700f6241448380611071029e00395ff12090216042881a81133c8c4de408580ba33aa01cc00700ba00e44af407f800e24aa03bc00712920b54155405d800e029a02cc66b0169013e80e896e8097139c7c540418096243200dc1f10c9100264a28451126d001e0048059000d002603f80078082001c00d80250012013c69d93dd028a0212027c07703ae001c03b804f00360174182821700f60a2414583a32432059a02ec009000e009400d807b00ee05bc0e0804f0cde01743ff87cb092e56d41828217081e353c0448167015200a409f87b724320762054c007042e0094004816f092e01040f78c81031501760b78025092e103c51c80e30f3e0c1410b866d00ba135c4d7405d804a19b48f881c908f5013e03b81d700ee001c00d807b004a00240b78317092e070405482a1009e1f2c6198c4f0052103c24b805d005610041c7818b0682106c37a8734809f01042878077000e006c012800902de103c3378a3908360cfc5c0821b06d605341ce85b5009d02a6336840f092e017439c87b90f9a30cc62788910e6222241c7815680ef01dc02080071a764f740a2801b004a0024042c4c70b02278203bc01b000e0a3401280f7010a002400d828d0c9220844ea811d00ed021602080070a1e02a40428d3a8153001c012801b051a192440d84f7015102d62078b608153001c33780690012006c003807b051a192440d8aa5008219bc070890d128a0a3432488231a3e009448f80a91cca0dac91e80b502fa048c49740b5804a251432488231a3e20644d488211ab2047405a84d307f6172428586010642093a05ac9450c92208c68f881b0e16009405a901f093200aa05ac0250cda134423886d5111a170c2b5859081530a346c94085a7ba16ac0a540418012010414780410109017604582d31a9d010603f8007004a19b4003802500ba006c207804080bb001c0048941123e160471b894480830a343ae401b8082006c02cc009051d006e02080590082075c02081c70152017409f8041000e16040e08029003657140ec401b800e084c1708009015219bc0c89299003502a60208085800e0094004816f092e049c207802916a2062a02cc05903ad0106020807f801235da025c94311c62b7c84f40418c8a001c020804b01ca016403f82110cde009440d8a39010a103c24b841d010634d42888d0f01023aac08d82e90272091c29586a0813f0a740c880c91aea4c72042c0090096016448f407f80960844003866f068d01ae108829d1ed1012e3228007004a0334020811d00122434140864910422754035804b00ef250c4d9894480d7002448f805d800e19bc1098b808083001c004804100b2009448f86452046206a02cc8dd000d0106003866f00821b6402e8059000e0094207866d023a24245b294e680bb4914170810f064a26fa02cc0090097247c00480070db219bc3774041823a001c0128009008225044058c848083002400380251c6e04744a289151016539a01ec0df1219007e26c84db02c9001e020800902de023400384d5081e0b0c020800902de001c00f830d0109001e02081d7000e01fc00f40078082075c02081c7011a00f441f875f0152007c0038041011a00f441f8c6b02d2210c68f8559001205bc2d58213194e012c24a81670b06320c0f684d1013d00f602081c7011a19a400f800700462bdc1af84d1007901060048d7700b224b402c8041023a001c00f85ab0012247c24b8645081e206c40c8a39145a106c05b812480b3016400f805d00d61924146807724d101ae02e8041001203344a5405d808202d420b849709aa19ac08e86ad0baa120c02e88910c9214bc398881b1a8a01aa05ac041001202d47048d62816b010426a866b00b2085c339811d000e007c2d580090ada143c6a18155051a192440c8a2d14b21ab417a85c3206a086202cc0091aee010402c892d266e408423a4059803e016440d8041023a002433680b521f2252a05ac0410cda007c02c8819145a206c51c800900c602d426a8f18816b103c003801f0b56350c19f84970835018e58e890c80b3001c2d5864928c609cc146827d24be56f41e283ce808300246bb8040809716ac65384c1097e01140c9849f223100f62d5856d1a8600f47218dc300c5010600f8041009601fc496404b8082047400f800700960164146864910422754a5d807f8ab2085c3768511022a01fc12b8d67070101fe07e869706cd0166003801f0096156408e8009042234d42328d0f00b201fc26883810a0620fc54a864904e622ec0ce826c80ff156405c405985c20d9a025c03d1136046427380cb14e50106025801f000e010402c807f120e24b44b4891b29ce20644d482811042275440d8aa501da03d447892c305da363417b85d311221c3444e871d110a02d207ac5590b560e6c2bd83d727aa43b416684c1097e18cc24340ed92d2246c9618d8d02b60f7c270409f8b560e6a03fc01f00fe001c2d5892d0ab2084c1708ca709020b3203fc92d000e007c2d5821305c2329c1cd8495098212fc0228193223209040c381ed067e311429e40599236539c40d8aa5000e007c2d580090ada143c6a18059120e)) (q (ReplayFast.packedGroup 6 0x41440d8aa500621fea0c7c037041208943238819145a063c0878b99181a00c4098418f903228b440d8a6d044200c45c9818f11fd088640c8a2d103629b426a849b21224edc37f946f08ae0802018c21702421bb42888d0f00621612104c07f09ea249446f8c1b035e206c41088190962172c197417b893605ec6fd418f85b2244c076c38704421bf201bc23d006e026e08280fd182201d641089d501c100de04d803700ab2be448d4037844a04dc04d80ed031e00dc2c985bb046e135493e883d018900de1aa8353043615ec9c28209008a08dc02a84d500ea03140f88036831f15ec0cc81f128c6206451680c509a21354090818f0b76043425e848e831f0484047853f0436063c11840eda66e0fa4076409b844a15ec1158649103629b404d892d042e065420c84950936164c1c1808f070250ac18092ca813708942bd81370456192440d8a6d047e09041aa83530136164c2dd8dfb046d026e10b857b270a50ac104804501360c52120c57b0332085c1158649103629b412085930831090604785370a7e18bc0c7823109361f12115c44903e2262c1158331033108fe1f48260847b23fc48388f7212e304211bc10d024212f41c242359cba121a118c115046208ce25e84b9008908c60f88433010633445f7419988c2066454295c2845f4f643234229804a04bc24d816b044f09d468242258072088e097827502d600a45278418844313ec37f909109b2223202ec05d0bdd087602e87ae800f001c1934219800e0d6a057c007015d085600384f0841f001c234420d80ba157a07cc05d01f103c602e80f0840f001c2154067800e019a101c05d05b5080602e843a83ff001c21a41bf80ba06fa036c05d00d907f602e881683f701742ff41f980ba28720fbc05d082107be00394ee83cf001c61c41e5800e3e920f1c05d14e1078602e94b083bb001c63341db800e2aea0eac00708ed073e0038af08393001c5dc41c580ba265a0dec007056506ee0039100836b017479141af80ba50620d3c0072515068e0039450833f001ca01419d800e13920cac05d152d06360038dd28313017429c4187800e21420bec007096905de003961e82eb001cae74171800e0f420b4c05d233105960038a0882c7001c39b416180ba53e20afc0071dad0566003942e82af001c9d24155800e11f20a9c0072995053e02e9476829b001c107414b80ba2a1a0a3c05d2325051602e90a482870174804414180ba2a3a09ec05d1e9104de00381bc8263001c48c412f800e06ea096c007120904a600381a6824b001c46b4123800e252208dc00712d9043e0038966820b001c4ba40fd800e24ea07dc00712bd034602e859080e7001c4774039800e01cc4af803901a200944ac8989103629b403080f481ef0e944b040f5800e37ec4af40e380ba397ca49806d103611b42a740df89aa038a068c0730072001c02e895f12c25224030949309b6037a039c00700ba00e4039802501a2259c24d806100d9034603986471036461c00386471042275449580671232163c06840f380ba169c257806c81c3001c9f4404d80ba191c40c8a2d023a20844ea881b26662094379804d224e0bec8cc83ff04c9013602e8f2300fa013416b874d26565062039c0730072036e003896721ae25d205ec05d1cbe206451682770dfa0b5c0d74039800e017405e80250072257c24d81bf10622a549d88648813b001c9ad403980e602f403d8039194a104c003859d004a0474323881b10462a845528d1f1256019c48c822105a61c0c38088890e321e0411389b90a3e03ec22d83491cda027420640bd817a001c2fa935b01b638e409640db800e17d483540d990362064550870b145a001c4af85f52712389c60e8daf07b246e40ae8ca8819301742d284a500d902f600380bd01b2258205ec00700ba02f44af937501b624ca05ec0bd0191036e22b82848193001c02e896d014e0b547118646817b001c06d80c901c206f42ba915f089207c405e836306de0e042ef80f281db192454a876c81c3001c06d80c9037a24ec6088819145a2094379881b154201fc28d800700ba06b42c9859d01c224645dc801f15ed03862ba81a101c23c7c2b0861d040e0012070c2170226032c273830302c605d206dc00700ba029c06d895f01c2366c4cc40db80e6001c256800700ba191c41286f3103228b408e8039014e16740768bb901b6297444440ed800e24ec22b80e51eea01743238819145a047435684111046347c40d8aa5154217bc44a81050e250396003831c81bf001c02e895f00da12c425785ef1ecd0326003805d014e03244af849b27622a5a064c0df0c8e462406440e380ba208c68f8819145a206c5368dfb0936164c1ba40c98c8e206c550851b000e032405381bd000e13542c9896d0aea191c21188191046170c5168d1f0c3629641fb80e312560bd45dc8e911caa0a8c46b40e3876620943798819145a06b408e807905a604a48de85250e91032606480e1000e01744af849b00d90386003806112bd032606480df800e03660398974819301cc06440cd823a1492064c007095a029c323881b154243543238819145a206c55280e100f3047403c40a78c8e206c55088fd014e146a05cc05d04a902d606c8a908153001c03389268113001c2a0407d80ba022201cc007007205bc15881bb0956001c02e81270376) (q (ReplayFast.packedGroup 6 0x19c492801b000e13a400b401b8096001e054800100920a34003801b0002072401b401b8002012414680070116001c0008049051a191c40c8a2d02c6206c5368a950472136c04b80010017537c45a4007800e0004024800b024a01d406e400b8002002c47b88ff010e2402005c001051a001c00d8819145a01240428e571a2a0574146801b103228b440d8a6d012e07c414680010036208c68f881b14da13fc0d9400781c20a34000804904720324077812d021e046c0f38123152207ec003844d1036040417d84d9154a002a077c0c3051a000432388211ab203bc4808f65030103be1468647103629b40778647104227546ac881b14da03c48198d1509a22ab422340f1800203c2064c0391e0e32b41f7846101864b9c57080c881df0004425894481c30a3400080490472191c40d881914da28b407080ef042e486417a92f703ce3d94078c84b1f1103be083807e81c300047838cad09a20fbc0f082170715032600081511de502c62688054815304bc000833d0381002600484ce8143048435b409785b202260a588911bca2222015c4dd019200aa042c00128d5016e008805480970004054403b82421bb201bc10f004f07ec08d4001804e000418b828d02d600b6144828b03b209bc0b3402780020c5c0138067051a075a013c001004e05ac01b8027011a05ac097823900020c5c070808d025e08e4139802d02de12ac014835f15fe075c17a9546806f0a2c0b3402d9e0e09cc1c0828903b2314c0eb4027851a00060138001023a08a2013c001004a01ec013804b025d009e1128001004e15b42ed87f9005a07c4324881b006e399403f4037844a15b400085db0ff2143c0178677058d00b60138001004a040c07e84570c92206c044802d1a96048a016c2250002176c3ec856d1b621fe4230802d00b60cdc09d809701dd009e000807b004a089401b80a1021e081c0928649010a206c2078aa5024602240e9807f004e03f407884950162043401d8072821b15ecac440b181622f32078c6491046347c395882113aa22cc2a440b18cee0d4c29682c6814300dc00080a100f600940f88649103629b45528b0701e10286033802f1036006a01bc001004a00dc05081030262043c0398c1b010a208440c840f13aa26a409180b10a91040e000807b004a03fe16a849b035d02860008025044a03fc06b857b08c206641aa8353046a0284a2e807f1fa2086c09c8e8881ff000403d802505aa2ac201bc00100ce01fc07f800100ce00bc40d803681ff0004033822501fe192440d802f00fd03fe2bd822b1aed035e091840f010a035c07e401d80de00740bd40b184a60d840588b2281db49f440d40038606000a070c275027e04bc014835f083220cc41587f5145a0344603846d0fdd037e40d881914da1c2c51689bb01a211b4603408b91fe341c1028e5e80cb2a5445a405594da1c2c67980d1092a0e4201bcc1b11bd0006000811d025e05ac01b804b8936089a01bc00104b608e4112889b0196143c08e84e7088e0db408c80550c690006000803702de012c0978029043900de000808d00961354097849b02d6089401b856d0a1e227c13a8137037a170c0cd80df038d012e000808d02d604bc01b82250336071c02581d680ab04840eb4001800201540c784d501c204b40918a91089a14bc24b881b1032208c100808b0f3e28b468f8143027a03fc398806481c3126c6bb8649032a202440d4055800201540828907127a126c22b819480ab089401b889f000204dc2b6850f09aa015407e84570c9220645168b1d212204c42e180dfa49e40d46e287d880ab089401b889f000204dc2b6850f162a0f0c204805518ae170c0568593035237fa02ac49b09aa15b428780550ada227c2878487162a1fc41ce80051922086c0818b8080ab13d457e8ccd0b862b12025c0ed113500060008225006e143c070804b120e24b43ac86ed00a9012e11280370002037c11f88f48003012c6bb8001020a069c0ca8906800300dc025810d025a01fc0908d770c92206451681f70246208c39589a9044a143c3f8838100860724098814100022262086cd770c92206c112856d0a1e041c09088231a3e2064516881b14da35dc58a87f1070200140a48113091e125409e8195038a23e2083ca6d293e053a025c225006e143c44f848700960414483893d05aa115c12c8593073e08dc496404b844a00dc44f850f090e12f4025807f01fa048408684570d6e123c324813109a2180a025c037044a227c2878487097a15b458a87f10702001408383c909da370c8f581f11666261c0e5804a826b2b8c37e84a519e503b609081130911038603f80df824215b428782cf04f1012e3248225113e15b428780df097a0384090810d0666123c09a804a81c3192447a80ed121100de01b80e1011a05bc097813f03ae00a41af8b73015a20cc41581210fea28b406881f9180e0e3426884db11220c8c245879b021a057c02283a10725038601b80e1031f04140d38907267e0652070c0371aee192441089d5031e038432488231a3e2064516881b14da12ac100813d0389063e47c8261024500de112803702d6075c09f808d025e00a41af8419015a20cc41581210fea28b40688c0700460e342688217054e0c8a076c81b103229b451682d901d900de1128037031e041448388f1125a0b5460d81af0936) (ReplayFast.packedGroup 6 0x30f450240bd8942129408680bd128503ae0da81aa80ff022c03f8d7700c203b203fc08b006603ac03f864481df000424a92da81d700040518009089210bc50283c5041e49ec9fa408b81de00b600080a30116191440d8a6d0059022e00080090242084c224842f086212e48a8863480ff206c5368001005b028c0168fd080fb191440d8819145a20844ea8a6d023a2504086894303ee03cc03f807c80f707240988141113100ce000807b020a00cc07e8457088a0bd408481c880f7000401982a90012084c03d893d0936115c0f1861305a2414c4a5407b80f6044c09c407b8066002403d81131aee184c045894a806700cc08280cf023a03f46088819145a26a40fb813b02320724098814101d504ee00080fd182220844ea8009023a01ec02fc05f021d01ee00082a90aea395494b8019036d00ce03d8113006604e66bb811d0c8a206c40c8a6d135206fc3ad917282270004004821300a501ee004807b01df35dc04fc645103629b40df91872651022e6bb864510362064516882113aa29b408e8941125e250c58f848503ee26f403fc8b901f101ee00081210146332c86284b908660e141a7811480130004004807f00f622ec05d808b0322349c0b2809f0a2e0002045c08b00f6002414c812481170184004807b0ae651f45fa407b801203bc03f808b00f625fa077c001011601fc012800904e6064412285d701de046409180fd1a4e0594207845101061d92077c001011609140c8811301de04e4000807f004a1284004827303c61914168881b049228e4751413981de002422882811215044e000808b048a027c03f41018002555c16881e281df4ce4004408b8202002404580ef0205040600080090202022e045800902320184004811900fe00946fd8113106104ce4188a95023a087426f408b80fe00940998d770c8a206c51c94a90115031e20780c681df35dc07740ed81da1912080c10112fd04d614c81dc82670004108805281a717dc322404b8002349c88b835501a6012a03fc00900fe479a047c131050e0492045c08b01f501fe000821100fe0024139808f11763bb40fa944110fe01c60618a7300e1023e000929f252e023ca208b66825b01cc14d812482330a040984113952a10a2086c29711c5042e14c88d082070a5c0394101814608440ef40efa952485a029c053000101fe49683e903d22492004c00900fd02a6000806b01fa041405480cd107e2a5496f40cd85ea2962054c00102120392047c00103424a5c231942a80eb03340004009811e00940548075011e0094004800f017201d4004808f001e0004047802501de0022007c0070002164c00781a4811f023c08181012791041e000850f089204cc1d74101811e0404081c1fd1aee35ea080c001001201d42b680ab0a1e164c1fa80dd826e07ca047c0dd011e03fe076864681e3000403583f51aa209140ba83c706a60114a8a83b703d60d2a047d3c900020374004808f01df37ec4188a950c9202bc0f8408f800201d4004856d01ba08542c9808e81c304dc3e940dd9b3603bc06e8c8f125a249c24a80e10b8e19244108d5917b62472077c0dd279103860008449225607c206ec00100ea0024066c50f0ada02ac44f8045014a12f4219835300025454085808123c235cc1e4408f811e54545c040c9819a04d205ccd7724f101c600081091aea01c404a94248157000428795ca8153126c8948646814f184c4a2407580ea01fa04bc11d18be048a045c1ff01f901d603a81f1045e009449286471046347c41089d5103629b408e891d1bf613e424d888300de070c2054087911a04d2042d2dd000101ee770800080eb0024000822f004a02bc48f83f30c2501a600081911a4e127cafc4065820a1744211404b8002421c29e819102a100de69a8000805b12540df401791722234101400b97460002004c9f70c8d001e10f8001800e00040b58009005a0c5a004c22300030a3400486471042356400588db00020024480807b025a46b47c78c288017001c004800100f6029c48089070c8e2064516881b14da04b40058d071cae05a42e1953b08fe486c0a4808880170024003803711e90026004800b0246005c0828025081e0a340a2403990160092017c50f0037048431a400b8036002c14680390012001c00b8105004a19dc732836b06a6324491e839d030e0eec78082c88037002403f40178012002c098828d0c8e20644d495aa80170a3400480390c8e20846ac80070002002c082806904c618c4094848c8017001c07e800102361a9403f803700e607bc85d4009851a0744005828d0002251400d896f00120092005c28d0072005c16a8007005e0194025800b00020122025ce6506d60d4c648820b1ed500be146800b125a00bc323400b8096002c032401b802e00040cd891480171a9400b828d023a0004323801b152a002a032c28d0072001c16a81211702086c0d789db06a6125404184328097005c3529337051a04740328646806f02ac927401b85aa0a3408e8647035e206441284a7145a1bcc05c802a802f0a3407f8007051a00e405082d50002191c40d93c9065d001e054801b021e001c01b80168037001c00b801b00962be4489404b800e005c2748007002e000400d8af9122900be017881a8037006c03b8006806f488441089d5021e00040f2819c8037001c033807f000e)))) (q (q (ReplayFast.packedGroup 6 0x48c207802b007e046c0048133023a03cc0ba80fd010611440cf8091002500ae00585930056009c006803f0066046400481330c8e010433b8b810299009e005803f0066002409980250242009c5c0810e804f002c0e4810502320034013402b805600fe01f800b00660464323881b16da03ea020c819145a002c01ec131163a0412019c00b001a0024019803d0206191c4108d5902ee019c0f7403d801600cc01e8041024601240294041801a002c08d81b7020601cc88e80fc807b002c004800d00a6019c08280db023604cc77682f500be010408181fb007a043a02fc00901b604cc05181130291014e0198025001a002c08d80090086079c19a80fc8067002c004803300ce041401f81a50246036c0998eed0092040c3238819145a0332024c18701060862019c03f034a00ca020c00b0246002c004800d00ce041407d826f018e06ea019c02501b6002c00680090266010c7768d77021e0bd40ea402d92860e944a5402b801204cc06780f3034207140ba853d06a20252005c041005a00ac019800d001204a40058a23009200ac00580530b2606444bf8647103228b401680630081014e0168041005600fc01940418016002409981211702022a016c041015e00b2020c02d0056044c4bf8647103629b46fd803f801a0272016c0a300160024016850f008210cc01f83550a6a05aa020c4b9097a05ac0848044807f028c099842f0866070c1a9814f01d21612010c121030208cc010402b801600ac01ec0db001a002409981631dda030c0018c0505ea0c1422380491aee1344106402b801600240cd810d005500660cd801902ca0afc376402b832a06941378196803704cc00d400f8b26034a005c00d023a00ac01f800f001625fc05a8040801700fc005400f807e00ac007800d00120094090804900f625fc323881928d628b401e92f705f22064516881b14da003408e8915121a068c1008147011100f6006803d05f24bdc2268f88807f00ac007800d001204cc0e582d11aee034c0f1859702b100ae007800d001206dc05180af00163f44684897f02a212f424a81d100da164c0c9400f8012003c01f802b00ce0192015c49b001a0474024817109aa1134322820d01f2029c0f18201063200aa01fc00f001a00940b884ab089a0622007c00d001204cc029800b013a01ba006c00f001204cc03f805f001a019c4bf8025023a078406b400f80120034033813300fe017c4bf8677004a02e4007856d020e49e2003c007007d00068da800083e72a6c000406b80d600020f5c5c1000107a62c3800083cb0f3c00041e18ade00020efd55700010776141800083a70d2c00041b183620002057c0af0001006600c800083a325f400041cba53200020e2c5d70001070e3688000837b3da400041b7848a00020d9ca3d000106ae179800083532cdc00041a5950200020d0d5bd0001067688b80008337332c0004199a4aa000208bc1170001026604c8000832b39ec0004095812a00020c9d087000106461fa8000831f0da400041879a4e00020c0d3e5000105ee6fb800082eb35e4000416ba7ea00020b4d2970001059694f800082c735d4000415f800e1daa0aed0c50001056e8b88000829f414c000414ba19a00020a4c873000105166cb80008287336c00040a5814a0002051c0a3000104f61088000827708ec000413984860002099c2130001043616e80008213064c00040f383220002077c29d0001036e14f8000819f0aa400040b980020034012800900fe084c2b7849b00ce017c4bf806d0c8e06bc410882313aa347c05c8613121a0b5c27c8889128636342e9840a81730004004821300fe00342b78d7680ff000405c800d001203ec33b8025042603f4608881b147201fc0ff40b980020034030800900ce19dc0128213006601fe0518fd11a120bbc31a406f8002028c004821300a63f444bf849500d901960308033826637ea006c00100de041400482130066017c081811d001a1354032810f0a1e15b405580fd01ba4b7c2d68819036228b40e49194801b000400482130066017c006807f0a1e15b405580dc80ff000400482130066017c037810301b501be0008009042600cc02f80b924d2191c40d8a6d00de143c2b680ab01ba164c6fd800c80df000405c8009042600cc02f92690c8e206c08e806f22ea02bc4a5406f800202e44b4893d0012084c019805f24d2191c084891b08ae04dc4118d1f103226a441089d5103629b408e807f1296069c0a3806d09f201bc2a488890e262244452815b049902e6000803301e6143c2b695cb019e0024109805f01ba164c2d695bd04e602e4077806c8213000400482130066017c5d140f38002033c00482130066017c079897f0c8e206451680af00c735dc309806281e70004004821300be002a067c0010012084c019805f019e143c2b695cb01ba003600081210b760b7c00640cf80020024109803300be048403d897f0c8e2064516881b14da047409b807f019e050497b8e0903ee0712067d4cd12fe435a03fc0010012084c02f80a3140a4b6c29984bd0b7501ee0008465006d017e00082a90322175c0424033806601fc07d81030c8e206c41088191472275407980fd135228b408280cf023a07fc0fb807b0012017c021c001024207d41c0804280bf000408e805e81e7000403f80fb0066040c323881b1542) (q (ReplayFast.packedGroup 6 0x5c00e8003004e252c604896e8007007400b800b0c8e000400181f1103228b440d8a6d14720084064894b094201b47ea8593016d007600b800b0c8e000400188210e86206c5368819003a03c462c80278042191c40c8a2d103629b4064401d8016002400886170ada02ac44f8045023e28b406440178002000c006c009026600ba003c00b001204cc2b68011113e02ac0f6815d008a029409c40038006001c323882113aa04740274003800e000c3238819145a0474aeb94cd074a537a001c0070c8e20846ac881b14da0004001800d278e009c00e8826801b191c40c8a2d023a575ca35800d002d000e00386471042275408e804f000e000c01689448007191c0038819145a0474aeb946b002e058426880030065005e4108d59103629b44b18e2506363402001c11d000e00043238819145a058426880090892000c0188017092a0402019c64710422754a69843e803b0b440ef400d8c8e2064516881b14da051c41089d5112e06d417d8032800f00342098647104a1bcc411872b1042275440d8a6d0002002c003896911b24cfc233801d123600ac35a8033911a224457184b300d900ae0058009026605e417b827f00660ca200ec00d0c8e206c0008413001204748ba801e800f104c32388231a3e2064516881b14da2a540008009023a001c090801f018a13440a3802b006a53340a08455023a007201ac819145a20844ea881b0ba2016a019c2d10106074a015c00b11a22e6446240078c8e2064516881b14da28e42509197028e001c22a8fd5076201e2003c00b000e234200fc133024200ec2888d0f022a020404c85bb003e077409d82cc803f04840f28b3f0709005e00d851104ad001e2e88006801b191c40c8a2d001a005c4a580d52869005e000800b00120044171800b0c8e208c0f88d1f103228b440d8a6d152a047406281f709b2435c4688185002d00760c281f7002d0046079857b03d20cec2dd80a502d50036323882113aa0004004811d001a250c4a58e091a2a150c2688361281e00ec0108006801b000400481a900620034005864710461cac68f882113aa206c536811d000625a446c88f1127a008400e40038c8e2064516800b00063132003c819145a20844ea801101bd000e24d85b88003002c00181250002048c22a8009000e019c0478649023a00e2003c00b00060494000812308aa05f42fa8003020a0004091800b024a316c40c8a2d01f6206c5508bc1104a1bcc4118d1f0e560a6422a811d039e001c0fb805d003e01cc44688910f421bf444e85a102fd007e00581250532041408e81ad006a007c8ca40078006041408781570006000408e89a702a9000600480010056001c0948a228057000c000810f0236002c092829910a5001e0008003020a001c0f78036800f000c0008025020a046c005811d040e036432240018006002c0928009026617d4019802b053200f433b85db00ce081c0e793591046209468f86f3087a07cc0d581ad000e134417e86d524360bd4223832905a20002003d2a90756001a01ec00300560414001811d0016049414c8647103228b424188231a3e081c0e7803709aa0eac45880e6806b0bd40b281c8805700ac019c0030bea002c0928009021e00cc14c803d00ce04c41038bd7007e20840f689d51b1a1ec42e185d306c2274c01a84d1088e53b40bd40359046347c0058003024a03ec05992a9006a22240af840d0c4d00fe0018009006600f400581250532191c41089d5104a1bcc4118d1f0e5606b433b85f501f6047410381cf0166001c24e92a909a2135c269888d0e921e8413280bf05ea22cc36a85c3031900f60058003024a0a640828157084500de001800b040e358a019c003021e002c0928025020a055c0c140038016000cafc809e802b048401b81b30a26045400a40038006018400581f101d9000e001802b80260022010c4a705ae06ba009c1330242006c0f98513022a0082006c00b03e1000e00680610006002c00480671d52191c40d8a6d1542004c012402791e225a43db896e801b0184001800b004e00ac45d800d00d900ae01380610065009e0018061004e35dc00588bb0c922064516881b154201b4004812100564cec0d38003001622ec3248819145a20844ea8a9500c201b403e80eb02a5009e004812100c2000c00580271176192440d8819154228b428d802b80c225644b093250162301a013c0610006002c45d8449001600ac1ee40178182005a006c0bd1ec5000e01380030012019c03280248007002c03080030bea04d4652803c8007000c0308027035a002c05d9359103228b401f804117e9000e01381ad001204cc07780031aee314c0028645103629b40df800d092a1284090839880830034005845511b2233c02688d0801b002c465894b128200344a1403f92b204444b0402780c2009c005800900ce02ec07f8024807b256c07b8958804f018401380338066002c4b093250ae6038a019c00b17ea112401584f32166042a015c06d0c8e125440d80930859009e030800b004e4d6440d8819145a2db44ac81110399009e004812100c2002c0778c53070207c43228bf51036073499280548027146c07a400d85320132005c027007e002c0198119001204cc3238819145a00344c1803c801b00fc01380af0066002c006810f029a003400580330232191c41089d5004e) (ReplayFast.packedGroup 5 0x390c1e18005002a170c011806b028a004c06e838102e605b42dd818f04290056004800f0ada04dc005850f0786390c77891a50fb2188c62b81b9008d004e004800f0ada002c72181370a1e0f0c00280cb00e20ae2008c0010051003e0018001024e002c0b784ab005206fc418855b05621482005c0010012003c2b680110016045c4c181d680170004005800e80230004001800f001215b4055850f011a004c0e38011163a20f493e859303220372009c0030002023400780090ada02ac44f850f027a01ac31a80e10b26004424d84d5042a49f40d887cb025500460048075001f000c0008007024e002401492d500250036090801b002a144c25c84bd022a0604022400b8022075a004c003000200240128029001a05bc00582a104390036000800300120034012849b005202bc0b381eb0016075c0998011033207640f6819d02720b440c58f9d0d0d0036001800100120094014849b19e620c42ad8b69024d002e00080770013000c000808d001200a411c835f0159002600180010012023411c800700520d7c005801f02de09ec1a6400b80020234004800706be04fc0088031173a008a004c0010006049c0058001027e023400484db2a0d00260008003011a0d7c014813f024e00340df8009106220cc26c855b0fea224473f80d10f365582006c003096212bc444889109b2541a005c08d09361354004c0010006023411c835f204d001e00081d6800704bc000c00b000e0494000812308aa00240018067011e025c0124001800e002400186770002002c0998067001a18d4007819d03a5003e000800902ba0d5400581250532000c33b81330c6a067410384330c9a12544118d1f03b5003600380090002004400580e4800f002c004800300ce02ec0038677004a000409995f90c92206c4118825147229b439586f3001a074c041953321ee050c465890d247a008401583cd010d003600580072bf20b4400180250936078a003c0090006019c00580bb0012000c33b8001026618d40e8819d086638a40e940038006001c00b8001001e002c047812502461154082811d00b20032003c003020a002c000811d001e07c400b808f000e0724326881d0235005e001800b001e0004035812d001202a4050400f8136000e000800b001204cc0018273002e003c001800b09e6042c00e800104e60024099800b117603cc0ad80bb010a15ec767806905ea1b1200ec3a50532234a007c00304e6000400580090266003c00bc1bd1175003e00b800304e600040058009117602ec079818703be052c052819d05a20d54025853d0892003a00bc0030002002c00480111175000e323881b14da))) (q (ReplayFast.packedGroup 3 0x305c011400d800a0004005813d001a0ad45c0400d8022000c0048001011a049c006800f02de465c418855b20f2062a007c001001a004c003800f0119004e0008009024e0144046400f8012000c0088001001600640b38cc5031500360028011001600040048003000e00340b78121024e023402b80432bf2004c0ec816902ca003c17a84e306de0154789883d07da36b4245818b0c5212547a2401380120004093808d055e27aa007c00b00020a940b2400b80060024000833c8013001400081c0800b00040048005001e143c0cc81d6800b000c000800b005205bc2558cf3105628b400780090ada02ac287808d026e) (q (ReplayFast.packedGroup 1 0x40048003001a08b4093400d804a0016001800500220004006825b011a015c056800b000e048400781331701003e0008005002200340468057024e) (ReplayFast.packedGroup 0 0x580050002001c28781988003000400181272022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477710 : (runProg 6 (evenMask 217) (s2477710,get4 s2477710 0) p2477710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h17 h21 h32 h48 h52 h53 h58 h64 h96 h100 h105 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477710 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1186 u22 22) u23 23),(R u48 Z2025 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z417 u105 105),Z3972,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1382 32),Z2306,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u29 29),Z4059,(R (R (R Z606 u5 5) u9 9) u29 29),(R (R (R Z606 u5 5) u9 9) u29 29)⟩,Z1571,(R u48 Z2448 48),Z3375⟩,⟨(R u48 Z752 48),Z1814,(R Z2694 u100 100),Z3635⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3862,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R (R Z1290 u18 18) u25 25),(R Z2142 u58 58),Z2909⟩,⟨⟨Z460,Z3993,Z460,Z460⟩,Z1405,Z2335,(R Z3209 u122 122)⟩,⟨⟨(R u6 Z635 6),(R Z4081 u29 29),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1595 32),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3430⟩,⟨Z933,Z1905,Z2764,Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1317 u122 122),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u57 Z3014 57)⟩,⟨⟨(R u107 Z507 107),Z4015,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1460,Z2365,Z3246⟩,⟨⟨(R u70 Z676 70),Z4116,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1704,Z2594,Z3510⟩,⟨Z982,(R u70 Z1946 70),(R Z2804 u117 117),Z3746⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3932,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1356,(R u107 Z2253 107),Z3105⟩,⟨⟨Z553,(R Z4036 u100 100),Z553,Z553⟩,Z1514,(R Z2408 u43 43),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u71 Z714 71),Z4152,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1746,Z2639,Z3577⟩,⟨(R u70 Z1095 70),(R u71 Z1988 71),Z2840,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,(R (R Z2059 u100 100) u112 112),Z2888⟩,⟨⟨Z437,Z3979,Z437,Z437⟩,(R u32 Z1386 32),Z2318,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z612,(R Z4063 u29 29),Z612,Z612⟩,Z1576,(R (R u48 Z2459 48) u64 64),Z3382⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1824 u52 52),(R Z2699 u100 100),Z3645⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3868,(R Z190 u100 100),(R Z190 u100 100)⟩,(R (R (R Z1294 u18 18) u25 25) u58 58),Z2158,(R u57 Z2921 57)⟩,⟨⟨Z469,Z4001,Z469,Z469⟩,Z1415,(R u48 Z2340 48),Z3230⟩,⟨⟨(R u6 Z648 6),(R Z4087 u29 29),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u32 Z1610 32) u64 64),Z2573,Z3436⟩,⟨(R Z948 u81 81),(R u6 Z1918 6),(R Z2779 u22 22),Z3707⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3901,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1321 u122 122),Z2223,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u107 Z516 107),(R Z4020 u100 100),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1477,(R Z2377 u112 112),Z3253⟩,⟨⟨Z686,Z4121,Z686,Z686⟩,(R (R Z1715 u2 2) u33 33),(R (R (R Z2618 u19 19) u49 49) u52 52),Z3545⟩,⟨Z988,(R u70 Z1951 70),(R u53 Z2809 53),Z3758⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3941,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1370 u123 123),Z2276,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z563,Z4042,Z563,Z563⟩,Z1526,Z2422,Z3328⟩,⟨⟨(R u71 Z723 71),Z4157,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u107 Z1783 107),(R Z2645 u123 123),Z3599⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),(R Z2853 u117 117),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3839,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1246 121),(R (R (R Z2086 u9 9) u33 33) u43 43),Z2896⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3983,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1390,(R Z2327 u105 105),Z3194⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,(R Z1582 u96 96),(R u121 Z2522 121),Z3388⟩,⟨Z886,(R u53 Z1866 53),(R u53 (R Z2721 u49 49) 53),Z3654⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3876,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1298,(R (R Z2167 u105 105) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z474,Z4007,Z474,Z474⟩,(R Z1422 u96 96),(R u48 Z2345 48),(R Z3234 u64 64)⟩,⟨⟨Z656,(R Z4104 u100 100),Z656,Z656⟩,(R u65 Z1670 65),Z2580,Z3443⟩,⟨(R (R (R Z974 u18 18) u19 19) u52 52),(R u6 Z1924 6),Z2793,Z3713⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3908,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1345 u25 25),Z2237,Z3096⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,Z1481,Z2382,(R Z3260 u123 123)⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1725,Z2623,Z3564⟩,⟨Z995,(R u7 Z1965 7),(R u53 Z2817 53),Z3762⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3948,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1374 u123 123),Z2287,(R u121 Z3137 121)⟩,⟨⟨Z575,Z4047,Z575,Z575⟩,(R Z1531 u96 96),(R Z2432 u112 112),Z3337⟩,⟨⟨(R u71 Z730 71),Z4165,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1795 u100 100),Z2677,Z3614⟩,⟨(R u71 Z1144 71),(R u71 Z2003 71),Z2857,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1258 121),Z2135,Z2904⟩,⟨⟨Z453,(R Z3987 u29 29),Z453,Z453⟩,(R u32 Z1394 32),(R u48 Z2331 48),Z3204⟩,⟨⟨(R Z628 u69 69),Z4075,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1588 32),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3417⟩,⟨(R Z895 u81 81),Z1889,(R u53 Z2756 53),Z3661⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3880,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1306,(R u107 Z2203 107),(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z4011,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,(R Z1427 u96 96),Z2360,Z3239⟩,⟨⟨(R u70 Z668 70),(R Z4110 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1682 65),(R Z2589 u122 122),Z3458⟩,⟨Z978,(R u70 Z1938 70),(R Z2800 u117 117),Z3737⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3918,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1349,(R u48 Z2241 48),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z549,Z4031,Z549,Z549⟩,Z1500,(R u48 Z2390 48),Z3292⟩,⟨⟨(R u7 Z703 7),Z4147,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1742 u100 100),Z2630,Z3570⟩,⟨Z1000,(R u7 Z1973 7),(R Z2831 u23 23),Z3776⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3958,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1378,Z2300,(R u121 Z3150 121)⟩,⟨⟨Z579,Z4052,Z579,Z579⟩,(R u32 Z1541 32),(R u48 Z2440 48),Z3352⟩,⟨(R u32 Z745 32),Z1804,Z2684,Z3618⟩,⟨(R u71 Z1156 71),(R u48 Z2016 48),Z2869,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1190,(R u48 Z2028 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,Z1383,Z2310,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z607,Z4060,Z607,Z607⟩,Z1572,(R u48 Z2453 48),Z3376⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1820 u52 52),(R Z2696 u100 100),Z3641⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3863,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R (R Z1291 u18 18) u25 25) u58 58),(R Z2143 u58 58),Z2910⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,Z1409,Z2336,(R Z3210 u122 122)⟩,⟨⟨(R u6 Z638 6),(R Z4083 u29 29),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1599 32),Z2568,Z3432⟩,⟨Z942,(R u6 Z1912 6),Z2765,Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1318 u122 122),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3052⟩,⟨⟨(R u107 Z510 107),Z4016,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1466,Z2372,Z3247⟩,⟨⟨(R u70 Z677 70),Z4117,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1705,(R (R Z2615 u49 49) u52 52),Z3512⟩,⟨Z984,(R u70 Z1947 70),Z2806,Z3754⟩⟩,⟨⟨⟨Z315,Z3934,Z315,Z315⟩,Z1360,(R u107 Z2259 107),(R u57 Z3106 57)⟩,⟨⟨Z556,Z4037,Z556,Z556⟩,Z1516,(R u107 Z2419 107),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u71 Z717 71),Z4154,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1752,(R Z2641 u123 123),Z3578⟩,⟨(R u70 Z1097 70),(R u71 Z1991 71),Z2841,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3833,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1210 u96 96),(R (R Z2062 u100 100) u112 112),Z2890⟩,⟨⟨Z440,Z3980,Z440,Z440⟩,(R u32 Z1387 32),(R Z2323 u105 105),Z3186⟩,⟨⟨Z613,(R Z4065 u100 100),Z613,Z613⟩,Z1578,(R (R u48 Z2460 48) u64 64),Z3384⟩,⟨(R (R Z791 u96 96) u112 112),(R Z1825 u52 52),(R u53 Z2702 53),Z3651⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3873,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1295 u18 18) u58 58),Z2161,(R u57 Z2924 57)⟩,⟨⟨Z471,Z4002,Z471,Z471⟩,Z1416,(R u48 Z2341 48),Z3231⟩,⟨⟨(R u6 Z650 6),(R Z4088 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u32 Z1611 32) u64 64),Z2574,Z3437⟩,⟨(R Z950 u81 81),(R u6 Z1920 6),Z2790,Z3708⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3902,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1322,(R u48 Z2234 48),(R (R Z3076 u52 52) u58 58)⟩,⟨⟨(R u107 Z519 107),Z4021,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1478 u85 85),(R Z2378 u112 112),Z3257⟩,⟨⟨(R u7 Z688 7),Z4122,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1716 u2 2) u33 33),(R (R Z2619 u19 19) u52 52),Z3546⟩,⟨Z990,Z1952,Z2811,Z3759⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3942,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1371 u123 123),Z2277,(R u57 Z3117 57)⟩,⟨⟨Z568,Z4044,Z568,Z568⟩,(R Z1528 u96 96),Z2424,Z3331⟩,⟨⟨(R u71 Z726 71),Z4162,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1784,(R Z2646 u123 123),Z3602⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),(R Z2854 u117 117),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3840,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1249 121),Z2117,Z2897⟩,⟨⟨Z448,Z3984,Z448,Z448⟩,Z1391,(R Z2328 u105 105),Z3198⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,(R Z1583 u96 96),(R u121 Z2528 121),Z3390⟩,⟨Z889,(R (R Z1874 u5 5) u33 33),Z2753,Z3656⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3877,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1300,(R (R Z2168 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,(R Z1423 u96 96),Z2346,(R Z3235 u64 64)⟩,⟨⟨(R u70 Z661 70),(R Z4106 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u65 Z1673 65),Z2583,Z3446⟩,⟨(R (R (R Z975 u18 18) u19 19) u52 52),(R u6 Z1925 6),Z2794,Z3715⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3910,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1346 u19 19) u25 25),Z2238,Z3097⟩,⟨⟨Z534,Z4028,Z534,Z534⟩,(R u32 Z1493 32),(R u48 Z2384 48),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z697 7),Z4137,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1727,Z2624,Z3566⟩,⟨Z996,(R u7 Z1967 7),(R u53 Z2818 53),Z3763⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3950,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,Z2289,(R u121 Z3138 121)⟩,⟨⟨Z576,Z4048,Z576,Z576⟩,(R Z1533 u96 96),(R u48 Z2436 48),Z3339⟩,⟨⟨(R u71 Z732 71),Z4166,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1800,Z2678,Z3615⟩,⟨(R u71 Z1146 71),(R u71 Z2004 71),(R Z2858 u117 117),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1261 121),(R Z2138 u58 58),Z2906⟩,⟨⟨Z454,(R Z3988 u29 29),Z454,Z454⟩,Z1395,(R u48 Z2332 48),(R Z3205 u122 122)⟩,⟨⟨(R Z630 u69 69),Z4076,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1589 32),(R (R (R (R Z2563 u18 18) u49 49) u52 52) u58 58),Z3424⟩,⟨(R Z896 u81 81),(R (R Z1901 u69 69) u117 117),(R u53 Z2758 53),Z3663⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3881,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1307,(R u107 Z2205 107),(R u57 Z3003 57)⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,Z1455,Z2361,Z3240⟩,⟨⟨(R u70 Z670 70),(R Z4111 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1685 65),(R Z2591 u122 122),Z3467⟩,⟨Z979,(R u70 Z1940 70),(R Z2801 u117 117),Z3739⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1351,(R u48 Z2242 48),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z550,Z4032,Z550,Z550⟩,(R (R Z1506 u22 22) u29 29),(R u48 Z2392 48),Z3295⟩,⟨⟨(R u7 Z704 7),Z4149,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1743 u100 100),Z2632,Z3572⟩,⟨Z1001,(R u7 Z1974 7),Z2837,Z3778⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3962,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1379,Z2301,(R Z3155 u117 117)⟩,⟨⟨Z580,Z4054,Z580,Z580⟩,(R u32 Z1544 32),(R u48 Z2442 48),Z3353⟩,⟨(R u48 Z746 48),Z1806,Z2686,Z3619⟩,⟨(R Z1158 u85 85),(R u48 Z2019 48),(R (R Z2880 u52 52) u64 64),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,Z2034,Z2886⟩,⟨⟨Z433,Z3976,Z433,Z433⟩,Z1384,Z2311,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z609,Z4061,Z609,Z609⟩,Z1573,(R (R u48 Z2456 48) u64 64),Z3378⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1822 u52 52),(R Z2697 u100 100),Z3642⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,(R (R Z1292 u25 25) u58 58),Z2154,Z2911⟩,⟨⟨Z466,Z3997,Z466,Z466⟩,Z1410,Z2337,Z3211⟩,⟨⟨(R u6 Z644 6),(R Z4084 u29 29),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1604 32),Z2570,Z3433⟩,⟨(R Z945 u81 81),(R u6 Z1914 6),Z2767,Z3696⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3886,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1319 u122 122),(R (R u107 Z2221 107) u123 123),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R Z1475 u85 85),Z2374,Z3251⟩,⟨⟨(R u70 Z679 70),Z4119,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1707,(R (R (R Z2616 u19 19) u49 49) u52 52),Z3514⟩,⟨Z986,(R u70 Z1949 70),(R u53 Z2807 53),Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3936,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1362,Z2265,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z557,Z4039,Z557,Z557⟩,Z1517,(R u107 Z2420 107),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u71 Z720 71),Z4155,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R (R Z1768 u3 3) u33 33) u43 43),(R Z2642 u123 123),Z3579⟩,⟨(R u70 Z1099 70),(R u71 Z1993 71),Z2849,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3835,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1213 u96 96),(R (R Z2063 u100 100) u112 112),Z2892⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3981,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R u32 Z1388 32),(R Z2324 u105 105),Z3187⟩,⟨⟨Z616,Z4066,Z616,Z616⟩,Z1579,(R (R u48 Z2461 48) u64 64),Z3385⟩,⟨Z882,Z1852,(R u53 Z2703 53),Z3652⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3874,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1296,(R (R Z2164 u105 105) u122 122),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨Z472,Z4003,Z472,Z472⟩,Z1417,(R u48 Z2342 48),(R Z3232 u64 64)⟩,⟨⟨(R u6 Z651 6),(R Z4089 u29 29),(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u32 Z1612 32) u64 64),Z2577,Z3439⟩,⟨Z951,(R u6 Z1921 6),Z2791,Z3710⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3904,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,(R (R Z1343 u19 19) u25 25),(R u48 Z2235 48),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨⟨Z521,Z4023,Z521,Z521⟩,(R Z1479 u85 85),(R Z2379 u112 112),(R Z3258 u123 123)⟩,⟨⟨(R u7 Z691 7),Z4133,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1718 u2 2) u33 33),(R (R Z2620 u19 19) u49 49),Z3550⟩,⟨Z992,Z1958,Z2812,Z3760⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3944,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1372 u123 123),Z2278,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z569,Z4045,Z569,Z569⟩,(R Z1529 u96 96),(R u107 Z2425 107),Z3333⟩,⟨⟨(R u71 Z727 71),Z4163,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u107 Z1786 107),Z2674,Z3611⟩,⟨(R Z1105 u85 85),(R u71 Z2000 71),(R Z2855 u117 117),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1252 121),Z2124,Z2902⟩,⟨⟨Z450,Z3985,Z450,Z450⟩,(R u32 Z1392 32),Z2329,Z3199⟩,⟨⟨Z625,Z4073,Z625,Z625⟩,(R Z1584 u96 96),(R (R Z2537 u81 81) u117 117),Z3413⟩,⟨(R Z892 u81 81),Z1880,(R u53 Z2754 53),Z3658⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3878,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1301,(R Z2169 u122 122),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z4009,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,(R Z1424 u96 96),Z2348,(R Z3236 u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4107 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u65 Z1676 65),Z2586,Z3454⟩,⟨(R (R Z976 u19 19) u52 52),Z1926,Z2796,Z3733⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3912 u29 29),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1347 u19 19),Z2239,Z3098⟩,⟨⟨Z539,Z4029,Z539,Z539⟩,(R u32 Z1494 32),(R u48 Z2385 48),(R Z3263 u123 123)⟩,⟨⟨(R u7 Z700 7),Z4138,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1736,Z2626,Z3568⟩,⟨Z997,(R u7 Z1968 7),(R u53 Z2820 53),Z3764⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3952 u29 29),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1376 32),Z2297,(R u121 Z3143 121)⟩,⟨⟨Z577,(R Z4049 u29 29),Z577,Z577⟩,Z1534,(R u48 Z2437 48),Z3341⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,Z1801,Z2680,Z3616⟩,⟨(R u71 Z1153 71),Z2005,Z2859,Z3806⟩⟩⟩,⟨⟨⟨⟨Z161,Z3860,Z161,Z161⟩,(R Z1263 u81 81),(R Z2140 u58 58),Z2907⟩,⟨⟨Z457,(R Z3991 u100 100),Z457,Z457⟩,Z1403,(R u48 Z2333 48),(R Z3206 u122 122)⟩,⟨⟨(R Z632 u69 69),(R (R Z4078 u29 29) u100 100),(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1590 32),(R (R (R Z2564 u18 18) u49 49) u52 52),Z3425⟩,⟨Z929,(R (R Z1902 u69 69) u117 117),(R u53 Z2759 53),Z3674⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3882,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1309,(R u107 Z2214 107),(R u57 Z3010 57)⟩,⟨⟨(R u107 Z504 107),Z4013,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1457,Z2362,Z3241⟩,⟨⟨(R u70 Z673 70),(R Z4112 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1687 u105 105),(R Z2592 u122 122),Z3508⟩,⟨Z980,(R u70 Z1941 70),(R Z2802 u117 117),Z3741⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3926,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1353,Z2243,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z551,Z4033,Z551,Z551⟩,Z1512,Z2396,Z3301⟩,⟨⟨(R u7 Z706 7),Z4150,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1744,Z2633,Z3574⟩,⟨Z1002,(R u7 Z1976 7),Z2838,Z3780⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3966,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1380 32),Z2302,Z3158⟩,⟨⟨Z584,Z4056,Z584,Z584⟩,Z1553,(R u48 Z2444 48),Z3372⟩,⟨(R u48 (R u32 Z749 32) 48),Z1810,Z2688,Z3620⟩,⟨Z1163,(R u48 Z2022 48),(R (R Z2881 u52 52) u64 64),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1196,Z2040,Z2887⟩,⟨⟨Z434,Z3978,Z434,Z434⟩,Z1385,Z2317,(R Z3183 u58 58)⟩,⟨⟨Z610,Z4062,Z610,Z610⟩,Z1575,(R (R u48 Z2458 48) u64 64),Z3380⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1823 u52 52),(R Z2698 u100 100),Z3644⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3866,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R (R Z1293 u18 18) u25 25) u58 58),Z2156,(R u57 Z2919 57)⟩,⟨⟨Z468,Z3998,Z468,Z468⟩,Z1411,Z2339,Z3227⟩,⟨⟨(R u6 Z647 6),(R Z4086 u29 29),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u32 Z1609 32) u64 64),Z2571,Z3434⟩,⟨(R Z947 u81 81),(R u6 Z1915 6),Z2770,Z3701⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3898,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1320 u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨(R u107 Z513 107),(R Z4018 u29 29),(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1476 u85 85),(R Z2376 u112 112),Z3252⟩,⟨⟨Z682,Z4120,Z682,Z682⟩,Z1710,(R (R (R Z2617 u19 19) u49 49) u52 52),Z3515⟩,⟨Z987,(R u70 Z1950 70),(R u53 Z2808 53),Z3757⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3938,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,(R (R Z2275 u100 100) u112 112),(R u57 Z3111 57)⟩,⟨⟨Z562,Z4041,Z562,Z562⟩,Z1525,(R u107 Z2421 107),Z3320⟩,⟨⟨(R u71 Z721 71),Z4156,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R (R Z1772 u3 3) u33 33) u43 43),(R Z2644 u123 123),Z3598⟩,⟨(R u70 Z1100 70),(R u71 Z1994 71),Z2850,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1215 u96 96),(R u57 Z2070 57),Z2894⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3982,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1389,(R Z2325 u105 105),Z3188⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,(R Z1581 u96 96),(R u121 Z2516 121),Z3386⟩,⟨Z884,(R u53 Z1860 53),(R u53 (R u21 Z2704 21) 53),Z3653⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3875,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1297,(R (R Z2166 u105 105) u122 122),(R u121 Z2939 121)⟩,⟨⟨Z473,Z4004,Z473,Z473⟩,Z1421,(R u48 Z2343 48),(R Z3233 u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z4102 u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u32 Z1613 32) u64 64),Z2579,Z3441⟩,⟨(R (R (R Z973 u18 18) u19 19) u52 52),(R u6 Z1923 6),Z2792,Z3712⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3906,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1344 u19 19) u25 25),(R u48 Z2236 48),Z3095⟩,⟨⟨Z527,Z4025,Z527,Z527⟩,(R Z1480 u85 85),(R Z2381 u112 112),(R Z3259 u123 123)⟩,⟨⟨(R u7 Z694 7),Z4134,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1724,Z2621,Z3563⟩,⟨Z993,(R u7 Z1962 7),Z2814,Z3761⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3946,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1373 u123 123),Z2281,(R u121 Z3132 121)⟩,⟨⟨Z574,Z4046,Z574,Z574⟩,(R Z1530 u96 96),(R u107 Z2427 107),Z3335⟩,⟨⟨(R u71 Z729 71),Z4164,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u107 Z1789 107),Z2675,Z3613⟩,⟨(R u71 Z1142 71),(R u71 Z2002 71),(R Z2856 u117 117),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1255 121),Z2126,Z2903⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,(R u32 Z1393 32),(R u48 Z2330 48),Z3200⟩,⟨⟨(R Z627 u69 69),Z4074,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1585 u96 96),Z2541,Z3415⟩,⟨(R Z894 u81 81),Z1883,(R u53 Z2755 53),Z3660⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3879,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1303,(R u107 Z2201 107),(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z498 u3 3) u9 9) u43 43),Z4010,(R (R (R Z498 u3 3) u9 9) u43 43),(R (R (R Z498 u3 3) u9 9) u43 43)⟩,(R Z1426 u96 96),Z2354,Z3237⟩,⟨⟨(R u70 Z667 70),(R Z4109 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1679 65),(R Z2588 u122 122),Z3456⟩,⟨(R (R Z977 u18 18) u52 52),(R u70 Z1935 70),Z2797,Z3735⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3916 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1348 u19 19) u25 25),(R u48 Z2240 48),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z542,Z4030,Z542,Z542⟩,(R u32 Z1497 32),(R u48 Z2386 48),Z3291⟩,⟨⟨(R u7 Z701 7),Z4139,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1741 u100 100),Z2627,Z3569⟩,⟨Z998,(R u7 Z1971 7),Z2823,Z3775⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3956 u100 100),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1377,Z2299,(R u121 Z3144 121)⟩,⟨⟨Z578,(R Z4051 u100 100),Z578,Z578⟩,(R u32 Z1540 32),(R u48 Z2439 48),Z3351⟩,⟨Z739,Z1803,Z2682,Z3617⟩,⟨(R u71 Z1155 71),Z2011,Z2863,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3861,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1269,(R Z2141 u58 58),Z2908⟩,⟨⟨Z459,(R Z3992 u100 100),Z459,Z459⟩,Z1404,Z2334,(R Z3207 u122 122)⟩,⟨⟨Z633,(R Z4079 u29 29),Z633,Z633⟩,(R u32 Z1593 32),(R (R (R (R Z2565 u18 18) u49 49) u52 52) u58 58),Z3427⟩,⟨Z931,(R (R Z1904 u69 69) u117 117),(R u53 Z2761 53),Z3675⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1312,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z3012 57)⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,Z1458,Z2363,Z3245⟩,⟨⟨(R u70 Z674 70),Z4114,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1693,(R Z2593 u122 122),Z3509⟩,⟨Z981,(R u70 Z1944 70),(R Z2803 u117 117),Z3742⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3928,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1354,(R u107 Z2252 107),(R Z3104 u122 122)⟩,⟨⟨Z552,(R Z4034 u29 29),Z552,Z552⟩,Z1513,Z2398,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z709,Z4151,Z709,Z709⟩,(R Z1745 u100 100),Z2636,Z3575⟩,⟨Z1003,(R u7 Z1978 7),Z2839,Z3782⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3968,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1381 32),Z2305,Z3178⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4057,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,(R (R Z1560 u23 23) u29 29),(R u48 Z2446 48),Z3373⟩,⟨(R u32 Z751 32),Z1812,Z2691,Z3632⟩,⟨(R u32 Z1181 32),Z2023,(R Z2882 u52 52),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477710 ok2477710)
