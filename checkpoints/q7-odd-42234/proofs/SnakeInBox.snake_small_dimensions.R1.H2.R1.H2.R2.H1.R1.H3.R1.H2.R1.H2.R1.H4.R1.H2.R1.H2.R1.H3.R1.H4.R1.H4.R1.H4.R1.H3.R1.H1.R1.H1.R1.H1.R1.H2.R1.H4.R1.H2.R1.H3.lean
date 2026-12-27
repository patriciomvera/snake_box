import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2463184 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584210991) (lf 155653) (lf 155653)) (node (lf 106113677910169) (lf 15301640209) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 680003)) (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (lf 35738356228129) (lf 53332555817037)) (node (node (lf 117108525703317) (lf 3309875) (lf 117108525703317) (lf 117108525703317)) (lf 846773498580123812) (lf 7822338331541218279556) (lf 53332622934048)) (node (node (lf 981871590655615122) (lf 14630469637) (lf 981871590655615122) (lf 981871590655615122)) (lf 270246767524986916) (lf 630859) (lf 8121098345))) (node (node (node (lf 1597603) (lf 7584210993) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 119856968712216) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 121510330671253)) (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 123159932829786) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 105180088500219139439820828)) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (lf 11745452199) (lf 113263053914246) (lf 123709890896033)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 1564857) (lf 6376005711) (lf 132506789388457))) (node (node (node (lf 1122439) (lf 1153054011731607728) (lf 1122439) (lf 1122439)) (node (lf 55528357437477) (lf 131952670539816) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 123709622493385)) (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 10994736874783114616866) (lf 15704457322) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033730115) (lf 139103322218653)) (node (node (lf 119307280507017) (lf 3342685) (lf 119307280507017) (lf 119307280507017)) (lf 91882494582086001678942224) (lf 128106595131529) (lf 811075)) (node (node (lf 4228112411) (lf 14630469639) (lf 4228112411) (lf 4228112411)) (lf 66524816023593) (lf 14966972615) (lf 15973834954))) (node (node (node (lf 237573) (lf 140754468700348) (lf 237573) (lf 237573)) (node (lf 125906229502117) (lf 116560715481146) (lf 125906229502117) (lf 125906229502117)) (lf 4362592303) (lf 423388948615282714)) (node (node (lf 46731190509587) (lf 3162407) (lf 46731190509587) (lf 46731190509587)) (lf 1417261) (lf 46734412161093) (lf 6376087631)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 8855301943827497287824) (lf 120410416455883) (lf 127558718357668)) (node (node (lf 8191210140627843104918) (lf 11274616849) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 123709085573321) (lf 8389533773)))) (node (node (node (node (lf 286739) (lf 7449960527) (lf 286739) (lf 286739)) (node (lf 123705863938201) (lf 16107044881) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 1744981)) (node (node (lf 253959) (lf 3227907) (lf 253959) (lf 253959)) (node (lf 26940786663433) (lf 125357748158536) (lf 26940786663433) (lf 26940786663433)) (lf 292768064666533920) (lf 68725718605909)) (node (node (lf 7822122132367603810436) (lf 3277113) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228259887) (lf 8412670172896167501956) (lf 123710025212121)) (node (node (lf 2214830107) (lf 15301640197) (lf 2214830107) (lf 2214830107)) (lf 270246767524872212) (lf 6241755205) (lf 7047028777))) (node (node (node (lf 172037) (lf 141303419363561) (lf 172037) (lf 172037)) (node (lf 3422904355) (lf 131951596797976) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 118761551593620)) (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 128105521160357) (lf 14630715482) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728417) (lf 123709890977997)) (node (node (lf 18143619768329) (lf 3342661) (lf 18143619768329) (lf 18143619768329)) (lf 16040452263) (lf 44535120437257) (lf 141302345441441)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 1564839) (lf 7449731147) (lf 131957033566376))) (node (node (node (lf 1122313) (lf 811059) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 105565196386356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 123159866671304)) (node (node (lf 5570224147) (lf 3244315) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 16912449656) (lf 102815948431523) (lf 102815948431523)) (lf 6644359235) (lf 9298154428528259072156)) (node (node (lf 119307817394325) (lf 3244397) (lf 119307817394325) (lf 119307817394325)) (lf 106114751783085) (lf 7969930299079227113608) (lf 1876069)) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (lf 11511308769138242289688) (lf 1712209) (lf 7584178277))) (node (node (node (lf 630813) (lf 770110) (lf 630813) (lf 630813)) (node (lf 8412526040113556504708) (lf 128655343566906) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732417495893935505438) (lf 122610379350219)) (node (node (lf 46732801155093) (lf 3162411) (lf 46732801155093) (lf 46732801155093)) (lf 3288703013) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 10404369013426366930962) (lf 11274616837) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3557187603) (lf 129207314784459) (lf 6644359207)) (node (node (lf 53330676293663) (lf 12482723857) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115755) (lf 132505178579145) (lf 13429788193594113032236)))) (node (node (node (node (lf 1204357) (lf 132507192090831) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 16912449553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723839311931) (lf 50583239802948)) (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 2066251531580122365960) (lf 138551887888456) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691421881) (lf 53332555767885)) (node (node (lf 1677910035) (lf 3309885) (lf 1677910035) (lf 1677910035)) (lf 7449468971) (lf 5302198343) (lf 123710025179345)) (node (node (lf 2214830101) (lf 16107044869) (lf 2214830101) (lf 2214830101)) (lf 103915996881045) (lf 13758980293) (lf 66527500738633))) (node (node (node (lf 1220741) (lf 132507191877809) (lf 1220741) (lf 1220741)) (node (lf 11476967587) (lf 102265856147496) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 6376022039)) (node (node (lf 663569) (lf 3293455) (lf 663569) (lf 663569)) (node (lf 8560118005452542083208) (lf 131956428636256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 139103053766869)) (node (node (lf 252219172996694036) (lf 3178833) (lf 252219172996694036) (lf 252219172996694036)) (lf 35737416622121) (lf 468418346611146760) (lf 9445746397716005126304)) (node (node (lf 14832607389) (lf 12482723847) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 4058707078566841499718) (lf 7449960523))) (node (node (node (lf 79791760605864921497911300) (lf 8389369917) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517145063587) (lf 123157382692916) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 1794139)) (node (node (lf 10134659219) (lf 3244321) (lf 10134659219) (lf 10134659219)) (lf 129204361715875) (lf 13624713411) (lf 6510338139)) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132504104607919) (lf 8560262142083443753096) (lf 7047258181)) (node (node (lf 12819112095) (lf 16107044871) (lf 12819112095) (lf 12819112095)) (lf 12953526441) (lf 62127843418185) (lf 8389484645))) (node (node (node (lf 1417361) (lf 141304224686305) (lf 1417361) (lf 1417361)) (node (lf 3154452519) (lf 109964048269376) (lf 3154452519) (lf 3154452519)) (lf 12953575599) (lf 122060556427466)) (node (node (lf 83418980840616371454885892) (lf 3309867) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 368677) (lf 125907571876035) (lf 123160269275294)) (node (node (lf 102814874558611) (lf 12482723845) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 129207314768067) (lf 57181181886502)) (node (node (lf 53330676293657) (lf 13422362641) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205571098) (lf 8855378520966094717072) (lf 13429788193593710182444)))) (node (node (node (node (lf 1335431) (lf 131957436039342) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 50583239688212)) (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750308872) (lf 128657088397396) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691389105) (lf 68725987057693)) (node (node (lf 10268893331) (lf 3277119) (lf 10268893331) (lf 10268893331)) (lf 11879702699) (lf 647239) (lf 123710025113761)) (node (node (lf 6241361941) (lf 16912449541) (lf 6241361941) (lf 6241361941)) (lf 101167217803412) (lf 14832738501) (lf 66528037642281))) (node (node (node (lf 73735) (lf 141303419117745) (lf 73735) (lf 73735)) (node (lf 29139809902627) (lf 119858042454056) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 6308904982)) (node (node (lf 1712273) (lf 3227925) (lf 1712273) (lf 1712273)) (node (lf 25841543503907) (lf 131956697071716) (lf 25841543503907) (lf 25841543503907)) (lf 9445602264933327044768) (lf 123709890928845)) (node (node (lf 88520954929301) (lf 3178845) (lf 88520954929301) (lf 88520954929301)) (lf 62125695672361) (lf 119310502125705) (lf 7181475939)) (node (node (lf 2214846487) (lf 13422362631) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 16040730831) (lf 7181262891))) (node (node (node (lf 7379454313395251101828) (lf 17181941948) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229436579) (lf 12080578612) (lf 125906229436579) (lf 125906229436579)) (lf 9298010295745849426076) (lf 51133398278171)) (node (node (lf 1220629) (lf 3178789) (lf 1220629) (lf 1220629)) (lf 1053937981860438178) (lf 46734143692867) (lf 6510338127)) (node (node (lf 7969822190145161560200) (lf 1105925) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607913) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 14966579355) (lf 16912449543) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 101553901283135817486237712) (lf 8389484589))) (node (node (node (lf 1679493) (lf 141304157569248) (lf 1679493) (lf 1679493)) (node (lf 11342766243) (lf 125357211287616) (lf 11342766243) (lf 11342766243)) (lf 864796144299262110) (lf 120960977551514)) (node (node (lf 99516339626131) (lf 3162419) (lf 99516339626131) (lf 99516339626131)) (lf 12684992683) (lf 117111747322053) (lf 53332690051105)) (node (node (lf 120407194820755) (lf 13422362629) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834773) (lf 1679437) (lf 7584161893)) (node (node (lf 87046201075363972919787536) (lf 14630469649) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 105016045559963) (lf 6107603027) (lf 925807))))) (node (node (node (node (node (lf 286725) (lf 909419) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 15302008932) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 679955)) (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (lf 35738356162593) (lf 68725987057755)) (node (node (lf 117110136316053) (lf 3178809) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 8412634141899923931268) (lf 436900847076114464)) (node (node (lf 981886983952629915) (lf 14630821978) (lf 981886983952629915) (lf 981886983952629915)) (lf 270246767524986900) (lf 5436448837) (lf 7584161865))) (node (node (node (lf 873787397950718084) (lf 62129856716849) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 120960776315076)) (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 125358956118106) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728441) (lf 105181121531399715726917660)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (lf 12819226795) (lf 1646665) (lf 141302345474209)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 1515687) (lf 7449747535) (lf 128108474212521))) (node (node (node (lf 1237127) (lf 9445818464106941382832) (lf 1237127) (lf 1237127)) (node (lf 55528894308389) (lf 11275272232) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138605) (lf 123709622493337)) (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 10994736881380318609451) (lf 138554169589866) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5570601027) (lf 139103053717709)) (node (node (lf 119309428007063) (lf 3318163) (lf 119309428007063) (lf 119309428007063)) (lf 91882494649641645491191824) (lf 128107668971721) (lf 811043)) (node (node (lf 6375596059) (lf 14630838362) (lf 6375596059) (lf 6375596059)) (lf 66524816023577) (lf 16040714439) (lf 15973834922))) (node (node (node (lf 368645) (lf 7449862207) (lf 368645) (lf 368645)) (node (lf 6641602578041397330052) (lf 119859250413626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592287) (lf 423388948615217178)) (node (node (lf 46732801122323) (lf 3211559) (lf 46732801122323) (lf 46732801122323)) (lf 3288703019) (lf 55531042054213) (lf 6376087583)) (node (node (lf 10404224882845128286226) (lf 1187973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8855301943827363070096) (lf 129206509478091) (lf 15369535652)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 34638710399027) (lf 132505178595529) (lf 8389533741)))) (node (node (node (node (lf 548883) (lf 7449960495) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 16107315312) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 51132995624981)) (node (node (lf 647175) (lf 3252619) (lf 647175) (lf 647175)) (node (lf 57727649128487) (lf 128656283091016) (lf 57727649128487) (lf 57727649128487)) (lf 292768064666468384) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 3309881) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449485359) (lf 1630279) (lf 123710025212113)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 103916265447589) (lf 630853) (lf 66528037642341))) (node (node (node (lf 303109) (lf 132507192074449) (lf 303109) (lf 303109)) (node (lf 6644129827) (lf 10201530392) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 120960574849172)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 138553095848026) (lf 128105521225897) (lf 128105521225897)) (lf 106115288670369) (lf 139103322218715)) (node (node (lf 31337759301641) (lf 3162443) (lf 31337759301641) (lf 31337759301641)) (lf 16040583343) (lf 468418346611163204) (lf 9445746397716005191888)) (node (node (lf 14832378013) (lf 11275395112) (lf 14832378013) (lf 14832378013)) (lf 1564823) (lf 6375989319) (lf 128108407095464))) (node (node (node (lf 40134926082057) (lf 679987) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 109963242962996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472861) (lf 123159866671256)) (node (node (lf 3422773267) (lf 3277083) (lf 3422773267) (lf 3422773267)) (lf 129204227498147) (lf 5570650179) (lf 9298167940976408625308)) (node (node (lf 119307280490633) (lf 3309933) (lf 119307280490633) (lf 119307280490633)) (lf 132503030849709) (lf 8560226109437932765320) (lf 6778806341)) (node (node (lf 3468267126628559306774) (lf 15301927012) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12953526453) (lf 53331750412361) (lf 8389533803))) (node (node (node (lf 630829) (lf 7382745150) (lf 630829) (lf 630829)) (node (lf 8412526040113757855876) (lf 131953878499386) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953575611) (lf 122610379350171)) (node (node (lf 46732801187861) (lf 3195179) (lf 46732801187861) (lf 46732801187861)) (lf 4094042157) (lf 97926681115943859833552900) (lf 123710025195679)) (node (node (lf 87421711769747) (lf 11275378728) (lf 87421711769747) (lf 87421711769747)) (lf 3959840803) (lf 120410416439491) (lf 7449665575)) (node (node (lf 35736342732825) (lf 12483436602) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115739) (lf 132506252353741) (lf 13429734147099646853164)))) (node (node (node (node (lf 1335429) (lf 132507192090799) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 16912621692) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 50583239802900)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174995301750325284) (lf 119860995244116) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421873) (lf 68725987057749)) (node (node (lf 2080579607) (lf 3162431) (lf 2080579607) (lf 2080579607)) (lf 4228243495) (lf 5302198343) (lf 141302345490649)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 846777897163456660) (lf 14832738507) (lf 66527500738601))) (node (node (node (lf 1351813) (lf 141303419314385) (lf 1351813) (lf 1351813)) (node (lf 11476983971) (lf 105564391079976) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 5570617367)) (node (node (lf 1187977) (lf 3326223) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 15033368672) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 121510733455517)) (node (node (lf 252215324504653832) (lf 3211601) (lf 252215324504653832) (lf 252215324504653832)) (lf 62125695688745) (lf 119310502125765) (lf 9445746397715736690848)) (node (node (lf 8117414157133615939732) (lf 12483354682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 14027448523) (lf 7449960491))) (node (node (node (lf 110512261243017) (lf 8389361724) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905424130211) (lf 125356405981236) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697964) (lf 52233044189259)) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (lf 129205167055019) (lf 13624729795) (lf 6510338127)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751766697) (lf 1663051) (lf 7047258149)) (node (node (lf 14966595743) (lf 16107233392) (lf 14966595743) (lf 14966595743)) (lf 12953526425) (lf 62128917192781) (lf 7181475917))) (node (node (node (lf 1679505) (lf 141304224686273) (lf 1679505) (lf 1679505)) (node (lf 3154436131) (lf 116561118134336) (lf 3154436131) (lf 3154436131)) (lf 12953575583) (lf 999920078253801626)) (node (node (lf 86321931657363) (lf 3178801) (lf 86321931657363) (lf 86321931657363)) (lf 499757) (lf 117111747289283) (lf 122610177917086)) (node (node (lf 120407060603027) (lf 12483338298) (lf 120407060603027) (lf 120407060603027)) (lf 31339638579237) (lf 981897982156300482) (lf 60480119423014)) (node (node (lf 87045020344130017658339344) (lf 13422960712) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 270248416591036442) (lf 8855446076609906966672) (lf 1957999)))) (node (node (node (node (lf 1597575) (lf 131407344681134) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 105563317338136) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 121510599237829)) (node (node (lf 1302663) (lf 3326217) (lf 1302663) (lf 1302663)) (node (lf 97318121824421) (lf 131955623329876) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 68725718556749)) (node (node (lf 10671562903) (lf 3309887) (lf 10671562903) (lf 10671562903)) (lf 11879702695) (lf 113812943986883) (lf 141302345490593)) (node (node (lf 6241624093) (lf 16912523388) (lf 6241624093) (lf 6241624093)) (lf 103366241058964) (lf 990906280989769924) (lf 62129453998121))) (node (node (node (lf 188423) (lf 1153054011731804368) (lf 188423) (lf 188423)) (node (lf 55528088969251) (lf 123156577386536) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 5503500310)) (node (node (lf 1204243) (lf 3277077) (lf 1204243) (lf 1204243)) (node (lf 58827831894059) (lf 15301804132) (lf 58827831894059) (lf 58827831894059)) (lf 9445602263833815416992) (lf 139103322218709)) (node (node (lf 119307280507029) (lf 3195229) (lf 119307280507029) (lf 119307280507029)) (lf 62126769446957) (lf 119311039013061) (lf 6778806339)) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 13893198023) (lf 61030076801099))) (node (node (node (lf 237585) (lf 140754468700348) (lf 237585) (lf 237585)) (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 52232909905995)) (node (node (lf 29138736029715) (lf 3195173) (lf 29138736029715) (lf 29138736029715)) (lf 1053944579064430763) (lf 55530236715075) (lf 6510338079)) (node (node (lf 1269787) (lf 1089543) (lf 1269787) (lf 1269787)) (lf 7084346957107568115856) (lf 12175328513094859710530) (lf 15571132612)) (node (node (lf 12819095703) (lf 16912539772) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 101553901350691461298487312) (lf 8389533797))) (node (node (node (lf 1417373) (lf 141304157569216) (lf 1417373) (lf 1417373)) (node (lf 11745435815) (lf 128655746220096) (lf 11745435815) (lf 11745435815)) (lf 1581121) (lf 122060489179290)) (node (node (lf 117108525670547) (lf 3195187) (lf 117108525670547) (lf 117108525670547)) (lf 11879686309) (lf 125907840344261) (lf 53332689952801)) (node (node (lf 120409073901723) (lf 13422862408) (lf 120409073901723) (lf 120409073901723)) (lf 29140480991253) (lf 5436448843) (lf 8121032805)) (node (node (lf 88521357631641) (lf 14630920282) (lf 88521357631641) (lf 88521357631641)) (lf 103916399583387) (lf 5704933443) (lf 7584211023))))) (node (node (node (node (node (lf 155655) (lf 7449960527) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 15704342545) (lf 123708011454623) (lf 123708011454623)) (lf 103366643761306) (lf 6107586627)) (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 31338833174565) (lf 119860189937736) (lf 31338833174565) (lf 31338833174565)) (lf 35738221944865) (lf 53332555816989)) (node (node (lf 117110136348821) (lf 3211577) (lf 117110136348821) (lf 117110136348821)) (lf 3288719403) (lf 8412670170696942895236) (lf 53332622835744)) (node (node (lf 981886983818403986) (lf 15033171973) (lf 981886983818403986) (lf 981886983818403986)) (lf 252230719546621972) (lf 6241787981) (lf 8121032777))) (node (node (node (lf 1089541) (lf 7583965233) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 125354526933016) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 990910679573102740)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 97318121808009) (lf 128657491050586) (lf 97318121808009) (lf 97318121808009)) (lf 106115557105825) (lf 105181121517887267174711324)) (node (node (lf 13745439023113) (lf 3260741) (lf 13745439023113) (lf 13745439023113)) (lf 16040452267) (lf 40136939708425) (lf 141302345441489)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 1515671) (lf 5302214727) (lf 132506789159081))) (node (node (node (lf 1368199) (lf 1153054011328954544) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 119311307448473)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 16107110512) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 139103053717661)) (node (node (lf 88520954912905) (lf 3178861) (lf 88520954912905) (lf 88520954912905)) (lf 91882494649641645356941328) (lf 128107668906121) (lf 7181459523)) (node (node (lf 4228112407) (lf 15033171975) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 16040845519) (lf 130857655943338))) (node (node (node (lf 630789) (lf 901214) (lf 630789) (lf 630789)) (node (lf 8412490009117514285188) (lf 123157785346106) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341807) (lf 414381199000682522)) (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (lf 3020251173) (lf 55531042086981) (lf 778319)) (node (node (lf 10404368998033204142098) (lf 10200743941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959857203) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 35736342749209) (lf 12080021521) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399003) (lf 132506252353743) (lf 8389435469)))) (node (node (node (node (lf 548899) (lf 909391) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 983057) (lf 123708011454617) (lf 123708011454617)) (lf 35738222026797) (lf 46734814781461)) (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 31338833174537) (lf 131954818023496) (lf 31338833174537) (lf 31338833174537)) (lf 292768064398032928) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 3178813) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3154468903) (lf 4899528771) (lf 141302345490653)) (node (node (lf 4093878299) (lf 15704342533) (lf 4093878299) (lf 4093878299)) (lf 103916265447573) (lf 761933) (lf 62129454227529))) (node (node (node (lf 565253) (lf 132507192074417) (lf 565253) (lf 565253)) (node (lf 3615787041520735256611) (lf 138548666662936) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 95509714830349899919622172) (lf 990910679573102740)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 125359358771296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197695649) (lf 123709890977949)) (node (node (lf 18143619751945) (lf 3195211) (lf 18143619751945) (lf 18143619751945)) (lf 8781505959783715651750) (lf 468414498119122952) (lf 8302034753247350751392)) (node (node (lf 12684861589) (lf 12080021511) (lf 12684861589) (lf 12684861589)) (lf 1368215) (lf 7449731143) (lf 131957033337000))) (node (node (node (lf 79790579942186610048679940) (lf 6577340466) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608580) (lf 116560312827956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139100905971885) (lf 119311240331416)) (node (node (lf 5570256915) (lf 3178785) (lf 5570256915) (lf 5570256915)) (lf 129205167038635) (lf 3615931174303144902723) (lf 1826911)) (node (node (lf 119309428007061) (lf 3342701) (lf 119309428007061) (lf 119309428007061)) (lf 106114751783081) (lf 8560262138234951729288) (lf 6778806309)) (node (node (lf 10805829787) (lf 15704342535) (lf 10805829787) (lf 10805829787)) (lf 12416622761) (lf 62128917192783) (lf 7584178253))) (node (node (node (lf 9887797121271134814212) (lf 7382745150) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1368103) (lf 12483231802) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 121510733373595)) (node (node (lf 83417800140907063963435012) (lf 3244331) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 401453) (lf 112713432342723) (lf 123160269373646)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 3959840787) (lf 129206509461699) (lf 60480119652422)) (node (node (lf 53328528777241) (lf 12885426193) (lf 53328528777241) (lf 53328528777241)) (lf 279256166205636650) (lf 132506252353737) (lf 13429788193594112835628)))) (node (node (node (node (lf 1597573) (lf 131957436268750) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 92369177608216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 33539064504349) (lf 46734747664404)) (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 3837174991453258285064) (lf 123159530176596) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421857) (lf 53332555767837)) (node (node (lf 10256524826167014998022) (lf 3211583) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7449468967) (lf 598087) (lf 123710025179297)) (node (node (lf 6241394717) (lf 983045) (lf 6241394717) (lf 6241394717)) (lf 103366442524836) (lf 14027432133) (lf 57731139051561))) (node (node (node (lf 1613957) (lf 141303419314353) (lf 1613957) (lf 1613957)) (node (lf 93469629776035) (lf 109962437656616) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 6375923735)) (node (node (lf 1319057) (lf 3178773) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 138553498501216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 139103053766861)) (node (node (lf 252219172996694024) (lf 3293521) (lf 252219172996694024) (lf 252219172996694024)) (lf 62126769446959) (lf 128106595147973) (lf 9445746396616225063072)) (node (node (lf 1302559) (lf 12885426183) (lf 1302559) (lf 1302559)) (lf 35737953542169) (lf 14027448519) (lf 7181459531))) (node (node (node (lf 6198790635083801870468) (lf 141304224522429) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697948) (lf 52233044189211)) (node (node (lf 10403111059) (lf 3293473) (lf 10403111059) (lf 10403111059)) (lf 129205167022243) (lf 111063963566275) (lf 794719)) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132503030833321) (lf 58829979623499) (lf 6778560549)) (node (node (lf 10671579287) (lf 983047) (lf 10671579287) (lf 10671579287)) (lf 12416524441) (lf 62128917192777) (lf 7181475885))) (node (node (node (lf 1286277) (lf 141304224555201) (lf 1286277) (lf 1286277)) (node (lf 10846892702916925472774) (lf 119859653066816) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819325103) (lf 122060556427418)) (node (node (lf 99516071190675) (lf 3211569) (lf 99516071190675) (lf 99516071190675)) (lf 11879686315) (lf 125907840311491) (lf 1843297)) (node (node (lf 120409073885339) (lf 12885426181) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579221) (lf 1053955576194228418) (lf 60479716769830)) (node (node (lf 87046200935750735069642768) (lf 14227767313) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279255615845777434) (lf 8855446076609772716176) (lf 7584211051)))) (node (node (node (node (lf 1335443) (lf 1974385) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 109961363914776) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 121510599237781)) (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 14228062292) (lf 92919941079177) (lf 92919941079177)) (lf 106115691323553) (lf 68725718556701)) (node (node (lf 10671546515) (lf 3350935) (lf 10671546515) (lf 10671546515)) (lf 12819243183) (lf 109964519030918) (lf 141302345474265)) (node (node (lf 3394471143134332141588) (lf 139271) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 846777897163456660) (lf 1695823) (lf 66527500509225))) (node (node (node (lf 319495) (lf 1153054011731804336) (lf 319495) (lf 319495)) (node (lf 55528894275619) (lf 125355600674856) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 6308806678)) (node (node (lf 1543675923) (lf 3162391) (lf 1543675923) (lf 1543675923)) (node (lf 58827831861283) (lf 138553766936676) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 123709890928797)) (node (node (lf 88520954929289) (lf 3244381) (lf 88520954929289) (lf 88520954929289)) (lf 62126769446953) (lf 128107132035269) (lf 6778806307)) (node (node (lf 6375612447) (lf 14227767303) (lf 6375612447) (lf 6375612447)) (lf 66524279119897) (lf 14966972619) (lf 495454789460115498))) (node (node (node (lf 368657) (lf 140754468700348) (lf 368657) (lf 368657)) (node (lf 125905692598437) (lf 105565599039546) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 52232909905947)) (node (node (lf 46730922074131) (lf 3227941) (lf 46730922074131) (lf 46730922074131)) (lf 1053944578930204834) (lf 46734412128323) (lf 778331)) (node (node (lf 50031738724379) (lf 139269) (lf 50031738724379) (lf 50031738724379)) (lf 8855234388183685070992) (lf 12175328519692063703115) (lf 15571132580)) (node (node (lf 14966579351) (lf 10200743953) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 114912858317001) (lf 7584129101))) (node (node (node (lf 1679517) (lf 141304157438144) (lf 1679517) (lf 1679517)) (node (lf 11745419427) (lf 131954281152576) (lf 11745419427) (lf 11745419427)) (lf 35738356260913) (lf 1810525)) (node (node (lf 117110136283283) (lf 3227955) (lf 117110136283283) (lf 117110136283283)) (lf 12685025453) (lf 125908377215173) (lf 53332555735073)) (node (node (lf 120409073868947) (lf 14227767301) (lf 120409073868947) (lf 120409073868947)) (lf 33538930286613) (lf 5167996997) (lf 7047258185)) (node (node (lf 106113677910173) (lf 15033171985) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 5704933395) (lf 7584210991))))) (node (node (node (node (node (lf 286727) (lf 7449960495) (lf 286727) (lf 286727)) (node (lf 106113677893785) (lf 15704662122) (lf 106113677893785) (lf 106113677893785)) (lf 104466155389082) (lf 6107586579)) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (lf 292768064666533936) (lf 51133398294605)) (node (node (lf 6641530511650192507012) (lf 3227961) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719399) (lf 8412670172895966150788) (lf 53332488618016)) (node (node (lf 1286173) (lf 15033475168) (lf 1286173) (lf 1286173)) (lf 270245118056103956) (lf 663629) (lf 8121032745))) (node (node (node (lf 73733) (lf 508967238012370992) (lf 73733) (lf 73733)) (node (lf 6644097059) (lf 128653061865496) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 120960776315028)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289445) (lf 131956025983066) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 123709890978005)) (node (node (lf 31337759301653) (lf 3293509) (lf 31337759301653) (lf 31337759301653)) (lf 12819226791) (lf 44535120453641) (lf 123709622460577)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 12819161239) (lf 6375989323) (lf 131957033566408))) (node (node (node (lf 1630343) (lf 811091) (lf 1630343) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472885) (lf 123709622395033)) (node (node (lf 3422740499) (lf 3195163) (lf 3422740499) (lf 3422740499)) (node (lf 129204361732267) (lf 138554572243056) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 8265136760400524181660)) (node (node (lf 101715631349909) (lf 3195245) (lf 101715631349909) (lf 101715631349909)) (lf 97318524526761) (lf 8560262142083443769540) (lf 7181459491)) (node (node (lf 6375596055) (lf 15033491552) (lf 6375596055) (lf 6375596055)) (lf 11511056563710483300376) (lf 8781650092566125297862) (lf 15772237994))) (node (node (node (lf 368669) (lf 901182) (lf 368669) (lf 368669)) (node (lf 8412526037914533249156) (lf 125356808634426) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341791) (lf 423388398255423514)) (node (node (lf 46731190542357) (lf 3309863) (lf 46731190542357) (lf 46731190542357)) (lf 368683) (lf 97926090784102505085681668) (lf 778271)) (node (node (lf 10404369013426501156891) (lf 10201636888) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3557187619) (lf 129206375243971) (lf 7449894983)) (node (node (lf 53328528793625) (lf 12080783412) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487963) (lf 123709085556937) (lf 8389435437)))) (node (node (node (node (lf 9518817198302440767492) (lf 909359) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7084274890716363292816) (lf 1187960) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026781) (lf 51132995510293)) (node (node (lf 647199) (lf 3293443) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 13422755912) (lf 26940786647049) (lf 26940786647049)) (lf 292766964886405152) (lf 68725718605853)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (lf 4228243499) (lf 4899528771) (lf 123710025212065)) (node (node (lf 6241361947) (lf 15704563818) (lf 6241361947) (lf 6241361947)) (lf 101716973625493) (lf 14027432139) (lf 62129454227497))) (node (node (node (lf 1122437) (lf 141303419363537) (lf 1122437) (lf 1122437)) (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 6376022087)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 128657893703776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197630113) (lf 121510733455565)) (node (node (lf 31338296188949) (lf 3342667) (lf 31338296188949) (lf 31338296188949)) (lf 1450033) (lf 468418346611163144) (lf 9445746397716005191840)) (node (node (lf 14832345237) (lf 12080701492) (lf 14832345237) (lf 14832345237)) (lf 104465954029718) (lf 7449862223) (lf 1925227))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119098552483) (lf 119858847760436) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 123159866572952)) (node (node (lf 3025491222364862709779) (lf 3211553) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 102816082649251) (lf 13356277955) (lf 6510338139)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030849705) (lf 8560262142083443769480) (lf 55531981545509)) (node (node (lf 10805829783) (lf 15704580202) (lf 10805829783) (lf 10805829783)) (lf 12416622745) (lf 53331750395977) (lf 7584178221))) (node (node (node (lf 1286289) (lf 7382745150) (lf 1286289) (lf 1286289)) (node (lf 2751782947) (lf 138550948364346) (lf 2751782947) (lf 2751782947)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 83418980732527781374738436) (lf 3260715) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4094009381) (lf 117111478853827) (lf 123160269373598)) (node (node (lf 120407194837147) (lf 12080685108) (lf 120407194837147) (lf 120407194837147)) (lf 11289668610479358230546) (lf 129207314800843) (lf 60480119652390)) (node (node (lf 53330676293661) (lf 12886089792) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636634) (lf 8265082710607389065360) (lf 13429788190295175299116)))) (node (node (node (node (lf 1204359) (lf 131957436268718) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 98966247473176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860085) (lf 414377900465750036)) (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 3837174995301750325256) (lf 125358553464916) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744829) (lf 68725987057741)) (node (node (lf 87421443301523) (lf 3244351) (lf 87421443301523) (lf 87421443301523)) (lf 7449600047) (lf 581699) (lf 141302345490641)) (node (node (lf 4093878293) (lf 1089656) (lf 4093878293) (lf 4093878293)) (lf 103366442524820) (lf 14832771277) (lf 66528037642313))) (node (node (node (lf 1105927) (lf 132506789224625) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 6308905030)) (node (node (lf 1450129) (lf 3195157) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 139103053766813)) (node (node (lf 252219172996677640) (lf 3342673) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737416605737) (lf 128107668906183) (lf 827491)) (node (node (lf 2214846491) (lf 12886007872) (lf 2214846491) (lf 2214846491)) (lf 66524816023605) (lf 14966989007) (lf 7181459499))) (node (node (node (lf 7379382255801213173892) (lf 17181941980) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565667) (lf 131953475846196) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401632412) (lf 51133398278219)) (node (node (lf 84672462880915) (lf 3326241) (lf 84672462880915) (lf 84672462880915)) (lf 837765199746654370) (lf 1613893) (lf 6510338079)) (node (node (lf 7969822190145161576584) (lf 57349) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132504104607917) (lf 58829979607107) (lf 468429893160960036)) (node (node (lf 12819095707) (lf 1106040) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 101553310987325458780586000) (lf 8389484621))) (node (node (node (lf 1417349) (lf 141303419248833) (lf 1417349) (lf 1417349)) (node (lf 96218610196643) (lf 123158187999296) (lf 96218610196643) (lf 96218610196643)) (lf 12819325087) (lf 999920078253801626)) (node (node (lf 117108257235091) (lf 3309873) (lf 117108257235091) (lf 117108257235091)) (lf 11611234469) (lf 125908377182403) (lf 53332690051153)) (node (node (lf 102815008776339) (lf 12885991488) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834789) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 87046201075363972919820304) (lf 14228267092) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559979) (lf 696403) (lf 7584211051)))) (node (node (node (node (lf 1597587) (lf 7584211025) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 116558433779736) (lf 3422855203) (lf 3422855203)) (lf 35738221977629) (lf 119311307415701)) (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 138552693194836) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744817) (lf 105181121531399715726983244)) (node (node (lf 711652314142883974) (lf 3178821) (lf 711652314142883974) (lf 711652314142883974)) (lf 16040468655) (lf 113263121064070) (lf 141302345474257)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 12819308695) (lf 5436465223) (lf 132506789388489))) (node (node (node (lf 581639) (lf 1085498367650955440) (lf 581639) (lf 581639)) (node (lf 29140078370853) (lf 128654135607336) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 51682550005782)) (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 131957099724906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 139103322218701)) (node (node (lf 119307817394327) (lf 3277149) (lf 119307817394327) (lf 119307817394327)) (lf 91880723694654925561987088) (lf 128107668906181) (lf 876643)) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 16040714443) (lf 131407411765419))) (node (node (node (lf 630801) (lf 16980345020) (lf 630801) (lf 630801)) (node (lf 125906229469349) (lf 109963645616186) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 423388948615282762)) (node (node (lf 29139004465171) (lf 3309861) (lf 29139004465171) (lf 29139004465171)) (lf 1053944579064422562) (lf 55531042021443) (lf 6376087583)) (node (node (lf 50031738740763) (lf 1187845) (lf 50031738740763) (lf 50031738740763)) (lf 8855301943827497320592) (lf 113813212455107) (lf 127558718357668)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 864792845361676440) (lf 123709085573325) (lf 7584129069))) (node (node (node (lf 1679533) (lf 141303352131776) (lf 1679533) (lf 1679533)) (node (lf 783718705347707014) (lf 12885884992) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356260897) (lf 53332555817045)) (node (node (lf 99516339658901) (lf 3277107) (lf 99516339658901) (lf 99516339658901)) (lf 12684992677) (lf 125908377247941) (lf 53332622934096)) (node (node (lf 837756402579759250) (lf 14228168788) (lf 837756402579759250) (lf 837756402579759250)) (lf 33538661720085) (lf 6241755211) (lf 7047258153)) (node (node (lf 123705863954589) (lf 15033573472) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637226) (lf 745555) (lf 7584211023))))))
set_option maxRecDepth 524288 in
private def p2463184 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8a621c40910bd31062fb8612987f079c3824c3d8aea19ea61dc8030ed930e636a8864986f14543b84c35886e27aa619c8030edd30c61e584ba985f19f43154c2d8c02220a615c6cd0ce130a606c8398984f1ac442b4c258fe620fa611c1eb01ca04c2442c95511092c060f788e59602024a445c093115a222c472827498431ef42c08558983f1f445094c1d81ca0e0a60dc0e916f130661db836508160e0244ec89d00d9305e3668730982b11ac2584c138bee302a57cc3691107220c57c4c1188ba102425b4c0f9082282a606c5150c6d302e0748612981310844294c0781d20e0a435c45f10d524ae4a9892a88ab13442c8850688a7115403d8452980b21cc5b6c85916da2d3a601c5eb10892d3e2258b4e980316543ad4bfd97fa2ffe35f885697fb215c42c86c1169d2fee58e857297f316642804bf78b32141a5fac85710b211245834bf387722fc60258136960f1adc5834bef87ba08340ab4bed8c8e1cca5f0c447072d2f7e1ac84b29767094c3ae4bb18d9e1c025d2c6bb09fa18b25aacba513192b5617f808092af102442c48b383c6055a3bac9950eea0f141de83c312d225b456a897491272d0c4c44775916625b4089889300c225740158029004e0e1459b81371092255c0fb88cd110622a44898b5508d20c4c18b87750c6a21924abc95d12ae1b545c888651786203c5b2c09308d222bc4a789189167044c4498975079626540878029004e2e0c09b897d17622d0c4c48bdf13222d94439887711652d960f18975079601844ae8b6503ee233444188a916aa11745d984b906b225a25b2c3cb172211741d7826d16c92f7e08787f9168e219422e8635075e2f161368772916726544c28879172211745d98b5312d1224e0158029004e224c4b68389026e102423f842103e2219c4cc89850ff221644388990912726540148027170604dc4be81f1130a2ec45e2889317b62662449c8b303c6214c33e889313221fe45a3886509061b3441385c90e612f164ca8b431312009c014813703e226145e2899910e22f7c4c88969168e0f3412f845f072a10f44b84bc588f6213c449887a916700ac013847f090a2f845e24893903a2d0c4c4806500c600ac0138b5312d20a64241886716aa200c45987eb11262532581cb0312752f7e4388bdf0f3226425f5c44d10b12fa639f878117cf14543b64be58d5621725f1c6b110bd2f864338b430ff226244c88b5384be2d4a5efc3c3005600a40138299026e0cf40f8899110e226122d1c5a10b452f761eb8b8896bb0f5c5ae4bdb8d76215a5ecc34d09612f0601680270f2e2f025b7c02d00522dba5ebc43107292f561eb835909612f4e049889311652f4620b83ee979f17543824bcd8bfe2f2e3678660979305f433d4bc7909618525e2c29912d12f0e4068864978317542984bbf887a217a5dec17d080d2ee6223885a95ab0ec456a8bb89777111c1ca4bb992be00945c1897d1686262412f8395088611145dbc081176b13fc3b14ad58f0a2e0c4bc8ad512f92ece015802707960ebc136878705292ec63c28ad512f12ebe3fc8bad8e6e1db25d5c51517531cdc3b84ba78e6e1fe43bc876e974b1f444c44ba3864e029a5d0c6d90e0a168e2d18864973f17b43d2884495ab1ddc3bd878713122b544b44b9d90061dd25cdc6b9173313e431148c592a623125cbc8690b5e219a5cac09302ca22ac5c9c955118d2e4636a8868971f13dc5b5c55f09a92d961e584b916ca1b544b4886506b22daa5c6c6370b5a21925c5c7ff10c92e261ac84b8970f10f42004b8588420e225c1c02d00522de25c0c25f0f461d725bfc73f0edd2df6438885696f713fc0404b798bee18525bbc41110a52dd621b840096e710dc42c4b7189e6188a5b7c6930c312db63618856965700b40148b2a96d71fe44c84b698d9a21a25b3c6d110d12d963c3802b004e0a525aac95d12ae21a443385af16a92d8e12f839496c310f442c4b5f84be1d725aec35909752d6e20583ec96b30f341d74b578d4e19d25aac80f01252d4e3d0875c96a3110442f4b4f889202025a6c5ed10ee21125a5c4fd0ec92d2635d8622968f1fe44334b438e6e2d0a5a2c4f100452d0e016802b0ead2d063418852967f144c3b64b3d8e6e1d5a59dc95111c92ce635d885c966f0d9459ac02b00520e12599c79f09fa1542598c5190c6e16bc3b64b2f8e7e2132596c50b0ed92cae2fc86149653111c42c48ef9196253c4774b2786ca105c1c04b258b320202591c4e30ead2c863f087e300d92c7e2218080963b164c42b4b1b860a0afa58cc4c10afa1564274892b12a6247a58bc5c30656029a58ac57105aa008a589c7390f792c4606c8612961722745854b0f82fa19d2586c4e30c212c2e3ef806c9613038c3094af1801e09145784b078d6a0202582c5bf0f8d2c0e4aa88ce960322ac443c06d110e227a57fc7f50edd2bf63e48aae95f7220c0718af99102003a57bc5710f8d2bd60758af3801e2bc6036888112a62272577c8a912a624c2576c43f10bd2bae218840095d3146c2b584d495cf003c049888512aa22aa572c8ab01252b8e3ed8ab095c313443e04adf87aa055a56ec2370ec52b6e27b876295b313f43ad4ad7820618a256ac4fd15a7097c3b04ad18f02295a567c78115352b365668abb0ef22b12566c77b0f022ae2565c03101a606840bf80950101) (ReplayFast.packedGroup 6 0x2a6454a87c30daa2d161668ced03c61c142e4883e962b0f4454e810f075a2c543bb8acf0ef61e1467b8359152e2a0c0f182b316c6014c0248a4d143e0ef409a4b15875a0f444fb897f168a2c5467d8a9b06b21e8425c84b30566073c0d48433027a0204601821099f72d1408787f91a0a33ec5418cfd8a2a33f2682c7f9137e27dc4bf88650d9a1b745498bf51a0a345454f4b15968a0eb408783d1137e27dc4bf8a97162a2a6c1ac84b90966073c0d48431086602046898a8319ba1b3436a86dd152a2a4c2f5820d0d5219343954d138f4a0acc157805304d2007408f4b158e6e1fe458a8cfb17ce2a0a58ac7f9137e25fc43286cd0dba2a4c6828b151a231f2454c4d05937e047c68980d516ea2a7a67dcb4507a225fc08c805310ca1b5454a820d0c8e12d46828158968b0eb408783d113ee2d1454d835910ee2a5436a886519ba1fcc54187a5056633ec02981cf095208440cf8400968b0eb408783d1137e25fc3fc8d11152e219436686d50dba2a545498875153e33f4285851515062d146898d15962a341a689c9bf13ee344c6834b458c8e2d12689c11f01aa101c33d82d30ade029a5a2c7a30232014c158854d04a62d1267eccfd0ed934463fc88650daa2a5443a8d0a9a1f135c686c5c90a91342e3ed8a9e9a130d6441e4d078f962a62671ca9b19c62a7a682c431086a042a681c7370e7e2a5c54c84f11a0315b426a4cff8bfe2a4a67ec8470c75210e43b85ed108533ee4fb897f096210d421980810bd220fa67cc6d5169a2a525b1c3d108622d8a58ac17b023a101c58a867a99ef27dc4bf8777159e1dec3c38785152e28dc5418359096210d42198cf5810233ce27d875a99e309b4677c10f075d33b64fb897f097212c44398409086a2a7c04088530f821a0c2b48a9299d710c42584ce986421f0a673c1af10bd339619f8093115223ca671c7db152d338639b87f90edd337e3ed8a9a99bb145431e4caf8d3232bc4294cdb8dce21a266cc477162d335e36286c30101335635f86c10101334e3688c5299a301f403f8450999f077c23c4ccd8ef61dc2665c399072a06b40844cc994d2104453d4ba3808a2e8a663c031006a18a2662c2fd08a1330e18e88409153254c4544cbf89a215d262ec031006a18aa15cc57b0d6227dc2fb86ab13fe283c501899f015219f43bd8737197e192c09082b90c261db459887710c7618dc18a80bd0dae325a15cc50b0af61ac4355867d13fe32fc324864b140627dc2fb80b9016631744f7861109ae13942a5861301b2280c28b8519024202d405986d50c721bfc380810f017a07a40f7814f05720f543d442b98a461cdc4cf80a912be20743d285d913c624c4499895312aa2204454889f116e003c049806d01da09bc11e8367057208b262ec57b0d621aac33e89ff197e192c4fb85f7016a02cc36a8639021e184c06c8c5c99830d941c04cbf93ee17dc36a861109ae322c31b4cbd84da1dc2645c0b90166142c28a8c8a99770b543e34cb98ae21f0265bc7db142532d631a852e9967212c3094c498a163122658c8290f8132be0c98700995b097c3b14c4998921f02655c4e30c3132a61ee84b0994f02e405989a30132153c2a884ef0a41328e3fc876c9933012c2964c518fe6219a2bdc57b142619f4429840918a1317e22e845f18bd31ae2ff8c0c8af715ec42a8c5193f619f436e85ff18a21984434815b08ba0fac62f457b993215ec4fd870918d6328c5054ca58da2318a651c0b9016a1ccc4ff8ca18ff2320a64fc5530f81327628a85d50a55326664c80970132206264cc7f30af627ec38480b9016a326464189fe99371e7c56c4c9990e21cca641c6d110c92c863ad84fd13e5231e22f88668af727ec36e857a915b22b404947bb8a2a18ea2bdc57b13f617fc38e899f0152257c33e865f0cc2219443486370c720c5c2d681c5098e031404988ab12aa231c44f892d0f7627dc35d8a131906214c505818d16411eee6208611031615f40b1855b07d61eec42645a5821e053a2bdc9fb13fe15ec0908c8f0cfa17fc3678b91038a219418b899f0152197c33086370b4a031464bc093115e253c4618114992b1e7c422457b8cfa15ea649c7a113c5324643988408af727fc4ef864f0a462e443688865062e17fc4cf80a90e021bfc0f385a3012622ac454895512a624b4498865f0c6e15ec26385d9188e156a647c6d1191b17fc31c4c3d803e05f461e4c8b8a9227ca644c10f0c79321e20b8852990b1e7c39b8a028e131c2404c80950de21a9c3794c83817202dc640c8650fe6210263fc7db141531f640c87c098f710242584c798206056263bc45d10d131d63fc886498e71f245034c718fea31be39f876c98db11fc3804c6b817202dc4204c69817202dc41f4c678fe62192632c0e90709318e2ea86fe98c30f4c0ab4c518cbe213443285530f761fcc3e08a068e131b3433e8099012a1bc437987090d5619ac6288a1313de21a4429845d08be102462fc40113d531761e9814e98b317dc6064c5198b227dc628867d18ba277c05b80b5188203a44f383cb0976102422388531425317605a80b302a2316e06c8c4098b3026404a870d0de1315e204885298ab090c1c44c5383e21c02628c10f13ee17dc3668638989f17dc31c439f82a20e7c0ac4c4d8bee1842625c6cf0dfd31263f9876c988f1fdc4324c458f22)) (q (ReplayFast.packedGroup 6 0x35ee05086f08ddf00cc01883988ddb1bbc05186ec9af3027c04d86f09aef077408f4d7589f215226b9c4ef0a9135c63fa8aae8f1f1e3c3cc8aba9adf02cc02c4d6d8f961f6c55b4d6b85ea1f0a6b4c93b0d06268a4e9c01d13a5359664387db14a534560218045075d2ebe03e817e96eb1f0c4edc763137f08c44df49d784862c9a4e9c0fd139f0e641cb82ff04c9272e0dc88a8938f0d941d982430701270e0f883bf091d26fe17b8262937721d45fe49b78ef22eba4d7c77b1685008e4c98022935725fc4d749a792ee26aa4cdc99b134d268e4c389a29343265c4d04959931e25624aac97b12a9254e4b7895292a3259c4a8494f9316253a4a3c96b128d250e4b989429277260c49d496388d62dd249ac963126924b64b0892c808300bc020403792b600da48ec025123926ce0198d14814f0c646b24059805e016202ac02f00a9015e0178056809f02ac027404d81560132028c0ab00a1013e01c804e809b00e402640518072014200dc01b014d006600c80a6802f005c053402393a6008a4d7c9bf004526ae4db8022934f276c01149a3938e008a4d0c9d7004525664e7802292ab26ec0114953935e008a4a8c9a70045253e4e58022928f26ac01149439366008a49dc9c3004524d64d18022925b2684011409d813a008a04dc09b0045011e0238022808b011401140418082008a01bc037004524764ac8022813f027c01140438086008a036c91d00d9003e48e800e91af247446b489b923a226a049c9430125223e4a1888e924b250c49a48d592862352451c94f114522464a78890911b253c4464913929e2492457c951115d22264a88888920f254448348dd92a22372460c951118122e64a888b89133254444c48f992aa23e2480c955128d23fe4aa893a91fb255449648eb92aa23aa46dc95511b522de4aa88b69163254c45848fb92a6244a474c95311d123864a988e0917b254c45e436f91fe0dba47cc8fb06dd22c647c836e915f23f41b748a792020dba049c8b10125228e457809280db229c03648a1914201b2448c8a300d9003e448800e911f223c007488d911a003a444c889001d359e4398bf4910300ac4404ccd8e6e3332611c3b518452fa63fa8be8973b1cfc5ce4cd9808e33621a1c0af06850d060578340868b02bc1a241f9815a07e20f9c0ad03e507de05681f683eb02b40fa40ef805203ba078c02901e10cfe057833e849700ac12542478056091a126c02b049909260158248822b00ec08a4275807a09d2274c02d09d12c660168b1889cf00b427344eb805a13aa2ebc0b10bad013e013804e809b009c02645db8162176a2ecc0b10bb10146013805081db00a40764d1585ee34526b2c0b71ac92fe601a8bf897ef00d45fb4521808e148228ec0470a39147e023851e8a0b00d42824059808201622fac0b90be917be05c85ee8be702e42f945f1817217c2083c031020d04260188108821700c4085435d816e0d721adc0b706b50d8605b836086c702dc1b1420f816a083a10ac0b5042901560208054842f02d410b40578082015a58dc2e31635084605a8210962f011c58b411f8086047a280c0350a010436018810c86bf02dc1af426b806609aa109c0b5042509fe022827e8a0f00d42834503806a140a284c0350a1109a6019826884cb00cc13242678066099a131c03304c530de05a8c369a2f00c468b4cbf8b2232fa22ac03508a9220639b87410e86003c124888112a623626b2c2f506bd358e0f883b5091135860d886cb00fe116a6afc87316e5357602981569ab715bc3384d598ade1f1a6abc7310e5608343264d55907a16e44224b1588d62c526a9c0530a9d35462b785c699cb1b6c6724d079a0e2a6a6a7c6cd0e59353602981589a97097415a48ab833e12d244fcd351012024c4558955113e1f643eb806c9a9313c426a4d478f8216443ad4d4583b210026a1c5eb0e61350616683fe9a7f066442948a99152024a69ec5630f8134ee2cc876298df14546374d3985e20e0269bc52f0a6212fc2754d358d3234ce21488529a631b6c4344d2f81ca10a41c14d2d83320e0a695cd0d0e0d22960368943114934a636e85ff0c6d349e0d7872c9a4b1a0c5494cdf99be2a5a269c4d30f81348e27a875a9a431cdc54b4d1f86b21e9441e4885910a003a493c943124d347633e8670924725444914d1b85a60ffa68cc40907fd24864aa89209a2f034c0d0810a9a2b08c41344d1380a6053a686c67d10bd342e11983fe9a0b0bdc1ff4d038fa22a6267dc4fb0ec91d7e129875e99f317a44224cf790062192577c5d915de024a67ac2d507fd33b6278875a99c309b41564b4d9a162a6a5a2c50b1a192c564fb897f07a22a7458a8777159e1dec3c28cf706b22a5c5418cf9168a2d340f189f7152a1c142e48c37080212a44224c37839a067c1084b4586b2014c10382b504ba33d258ac3d1162a0ebc1368c37152e2d1454185150ee21dcc42387f30ff218dc54d86d506b21e8454a887710792d1661b8a9707a22c541d7827904f61e8c67087f30ff2200c54d8a9906b233e442187c3168a2a52670c3af04da26fc4fb876f10ca1dcc36686d50dba142c54a8a9319c2029c102817b03c1338639f8a99137e25fc681856f1792008a61bc3d1162a0ebc136873719c230dc5414ce18e6e0f4458a83af04da33843b78a9b0fe6200c1ac87a51086) (ReplayFast.packedGroup 6 0x291414883bb159136ee2338dba852329143288ac9142227641488a8108be39b460c42918242266450889d908f6396c6608999142237e423d89d90242396c73f846508ce39346d186d915ca388c454889d112a395c1e9845d06ca10242fb884d0966089c19782910c2213840274e5b9bf2393411c8e6d1cbe119c23288631b45255e6ee89571b4d38d607580e3113a2284441889904de013c14a495792ae396c5218e351b41396e4ab83bb0766399c53f4e5589c618524abce551c6a39d44ab8cc09b47396c0f98da29cff0d941c280e901c637e47268b3510ce21a436d86d91cfe395c4548ae5112a2334479889d1726388c0f981650e0e0fd42e785d30446013c1a182909cff0c2c188831505220fd414981650f3a232473ec899009d39ee05580af05311e5627187950c22211c5914e7986160c541494e778622239273ac651005608e411f8e4d1cde39c4739ce5f1cda218c23384651786395a738c95b133e2fd2736c8690db21b6c4338e4d047200ac1b28e6d047e00ac711880f15c939be4b080a917e939763288e5c9cdb2c2473485fb0c2239ae262884c9cd3223444488cb115a05947324e67932e283c5fa4e6586220fd2731c85d0cea10240ad83ee9cc322a4572889d1c46139430c4e5f9c9a219443386db0db2119472bc8a9115a2b9444e8e2309ba2c244444e559cae1b5472a4e5d9c9a0d9442c8857081219f41f783ed172a2c262fe8b0889bb17ec26e86109cab0d94434846708ca117c4f689b512ea39346fc8da31cb639540f94e5b919a233c4548e231cb3168c37f4e5786ca19444f089a91466117c205886710d21b6c36c8e4d07060fbc1f680e3172923be0b288ef0581395642c8409180d394e55c87f7156d394653d87f714f9393e16587c29c9b0d9420a8e4b81d60e0a71ac96b13c62fd26eecda71c6a3772724c01b002e01126eec6d51bb9391e02582969c8316043de4ddd948a2b246ee8abd0f0e29141dd886908ca119c4328e210ca2373c50889d906ca39147208381070608e472388031c922f0c5724e49972623ac16083f3017e0592723c86908ca119c4328a1113b206640c5819110060fcc38182c10b4623ac5724e4190d2119423384151c8139163f988031586390e4df87c29c832f0c4cc8a1113b2194457288a9110e23343b18e37953e135c27e8a910b9e38e4298804b03e5383e02585309bbb2b241dd88651c42266450889d90f2638f46ee84151c1d38d66138e35153938461218737101e384271aca37077626f44fa897f13ee38d436d86d910ae2c1c71b8a730892216271bc36508be102c71b4e3f8f922b1271ec243198138ee3fc8ac69c73266450887010e0a161403689410d492e561888b949c6f0e0c1f784871ac6122405f8189066203bc45c88ac9c6b25fc4fb8bf51c6738545394e318b7a32fa717c6e30dc238243a388851c5e2b926ecc5f90c22198432f886910ca057c2be85a91bb138be2328e2d9016219a715c3bb0bf227f44c289c506ca090c4268e21070a1cec39e80eb01c6220c44e86871b6138a63fc8ab09c4f135c30a4e2589ae2b72711c6950d22221a710c3bb1bf30d946fc4e1f870a1836423860d0ead387633f85f91815386e2fd85fd110538663488dfe9c2f181c4444e1588be21a2709c2430e6e2f0c708c75715ca162c4434e0f84861cdc3fc87570b163724706c7ed00da25326eec243077637746604e0b8f3a2a22704c7451c0f18144264e0583e61c1a701c27104de2b9a700c6811bff173c37f4dfd89ae1d6a6f5ca431bd62b126fdc33d090d37e62098df7847e0e026e8cdd11beb335c42b4def957e17545454dd190b20bfc17c87630f861f1c27b85bf17f5369e6cf8dd11bde2a7c5558ab514b6276450885f70cfe184c330886901d2057c6d34def9b3e37d45288a4f1bce320c52a87f31bdd37d61b28df51bbf17fc6ef4df5952637ce2fb8dde9be31d9c4324def8f82215c42c8b1d03621b1a6f6c2370eb937ae19e83b3090d37466cf8dd11556296c6f2c5ff06ca377e6f2884c9ba3377c6e84de98fee320a6f3c8031905377e6cf8ddf1bcb21944238de38ece18da6efc365109a17fc4c189fb10d2117c6ef4de18666209a6e8cdd114a1377e5b68a749bbb21a443288090fa61f5420a8ddb88ce376623288e49baf17fc4264dd581de223445d4dd3881221826e8c9e712de2db45248dcf88be2e426e6c16115e5372e45c88a09b9302c405687049b8f230408a4dc593f6006c00b80191275370e274800f125137061b2884c9b7f1f245634da59b4a058a6dec1b9018a06240b14da788ca117c6d34dbb88ca325a6dcc8c1115936de0f98db59122234a6d9c6911b6313943084daf8e6e21326d6c6cf152536ae33f8c409b5323340f94da78bf219fc37f87010b46228c46981f3031219826d2cb9315c9368e3808ba10d2223926d0cda107820edc5174da194660eec52449c78816271a6cfc6d50dba2a826cecab30d062aa26cdc5b70b82153a6ccc995156627545068ac514561c0437f81ed03ce17362e985cd11c9365e29d853f107d36564a787d112b1364e0828445072d36461e2804b0531363e1928329046936363e88ac09b170b543e14d898f3e1d6a6c3c5bd0f8136162e085bd09a9360e3e58a289b0317042904c338e7e30ca6bfc1d902fd35b66b68abf0fa22ae26bec5c51032))) (q (q (ReplayFast.packedGroup 6 0x291436a886910ca117c795ca3310e61fe45204f2585221b54434886508be3c9454f8a7310e63be2792cdc910ca21a422f8f251e532b2453f88731e4f1fe45624f2590d2117c2328467077638847908b371b461c0437f89d9136a07cc43988cf13a2174c4434f23816202b43834f218776393278fca2d143621cc5144f1d88320b9c1f64de19002378278dc46708ca2b9278cc5cb0a2214ba786c5a30b5a14ba749c7e7110d381622f8f0c85233a4c52c829113ca26b44b68a51145e381436a886910ca32bc23384650fe63c4c34b8bc315ca221c3f387d90fc60bb4178878714a6295452b8d910f86292c4df8f178f3e1d7278ac2d70f853c4e434846508ce214c37f8e590832161c4724f1187da0fc41b681649dff191475a4e05942e3bfc52689e5135a279c4b6896f14a2381434b86990daa21a4432846708ca117c3f98a4907a63a8444382e10fce1f645298a550f8626fc3b18bb709fa081c0808d6f1da6292a702c9e5135a25b4528885316ee106420d86d510d2119c2328e049e1f163c2f74eff945e3bfc52c4f0d882207c42444f0793ce005c00d801912a53bfe528869310a6396420c841b1dfe2e42702ce59115236dc46685871c093bfe34989e5135a25b4233846515ca221c26e85870b161bfc3088863108e17f43c38e030edd3a4e74982911dfe3c1a785cef515513bfe77f83bb05223a4c7844d258d263492784cd9d190d3bfe74982911dfe3c1e51d8f059dea28e277fce9305223bfc763cec715423c0e20b8365190e3c061f7865510d13b1e20b8cc104720d941c18df91c7a2a84232846713fa26144e28c870b1a1a3c44388a515ca23c44a586e11d8e3acc7048b8b0fd53bfe74982911dfa3bd476bc98113f23b5a6d4cdc91cb21c0445481911b513bf677a8eba9df706ac0ac4ebb93f227044c08eba9df31fe454d4ef79cea2a4c77ac683190d06fe0df80c502c93bce0e281bb02693bc60e486d315c93bbe39b877f0ead3b9e0e08ea69d8f02fc06183f3109a0c3c7614e939d2619441488ec71dce28ea776cb9302c93bae1b284171dd3321c2c68df91dc6063c1f74ee79dc20eec5594ee586ca321c2c68df91a5e3b8e3508891127d3b8620b89fd130a0d946438d2d1dbf163435089411bf201b2763cec717213b7600c89469cef0d9466083ed10ce0bc473b4edb803226826e5cdcb01dd3b664fa897d0ca22a741dd8ed786ca105c6438d3507de21a434b86db1d4d3b1e74982911d8e3b5c5214dff8d2e37fa76bc6511d9a0ec41de845f08ca119c51b8ed58daa321c34b88651a6a285436a8a33135225ac4b489e313c21fcc44f8a3f1d42221c17087e30fce290451e87c10f8615a44df80810eba081c080879f1ade28d4769c5a519b93b462d68ecf8c7a18dc06481149d9b26a44b489e108be11942338365082e3b346438d3519820e0c34b82f101b61b544438891113a22944328ae5119623a44a5889f0ffe05943f583f3047a0b02766c9a912d2278420b8c871a6a330434b82f11b6d3b2e05e86030c7136de4438db715c93b2606c86269d8f0a447498eb71d470ec41dd83b91d453b162e587049d4728ac36a8a0d13aa283c4ca845f08ca119c22e865106ca105c6578ea1190e2194751867d0d2e1fcc44f888715820b9c1f9815b02ca32e433a867901761f0c2de89a104660b441d7811b003136de36c8e590b461a5c6db87049d871edc1604ebf8052009c3ba81329d6f321c33e8ebf1d6d3b063138a9c9d7f0d9420b8a0d13ea38f45008ebd815602c41c180d90c56135c27e89f10f3a14c275bc365166a3adc6438697082e34d423284670ca20d9475e803b000e00e46fc8ea7026a22941f986f911e221943d982c09d7b194475dcc870d2e34d4232846706ca105c6608df91d4e08e444388a507e62b9447886d90582227c4324eb786ca1b5475c8b351d6d3ae601f803b0c793ade64386971a6a3aba75ac4fd0c453ace6608df91d6308e45794eaf8daa117c23284671d423ab66fc88869d57180c06286389d5313dc3114ea786ca37e41c18891017e3a9646581649d43233c7508ae49d47232c46288a3119a1b64750c5a303e61c1274fc1bb0e013a4e1488e931cea3a6a74ec8a9190e1a6c34e8df911393a6e1b2841707da219c3d982b70fe61f0c5574e939d260a425c6c6e517193a662d686369d2f22a43f1889c9d2b1b945e14e939d2639d451d4e9388ca119c3288e75138a26144fe8ab31d230eec1b28417190e38846608e4d0706163411c80e30c1622744508889109a2314474874502ca3a0e16083f29ceb1a4c6434e598db239626d3c8a91d062b92148cda7052239d2747c5cd0dfd3a3627288e49d171fe452b4e898cfa374a73aca511cea2e42070c8a915ca388c73686130c22139426f889d01c2221273aca5b08be39d45244e8791522b947118e851cda184a742c0e701ba3a0e44e84dd11093a0647e8ae49cff1cf439d88849ceb279c4b78bf49bbb1b5462742919b4e0a4455a8ddd184e2a52739c803155d39a66208e5d8b1218526eeca3b1bba29dc22f886910ce0ecc4fe89c50b5e102c72e81bd0911397e2d785f70dce213439e873b1cd137764ff898717e9255e6b88ab08523369c6ee8957148a0a4472f8a2c9cdb17ec2fe88849cbf03a41dc8999142227641b286511c9a37e41c282391ce5396e11982d68523) (ReplayFast.packedGroup 6 0xac1c34ec78fc6376a2e6c0b10b993aee1f9823905813ade3ed8a889d5f321c69a86971d5b1f9c44e4ea382aa055c0d382129d37043c6274e658bee18da459c705021e22ca71cc3b9183a3ab26efcddf0ce1037e71c80df1e1238e406f8a431cca2acc36a8ea310d139965598e651cea2a72732cab3148639947854e77910a3c6a71cc0df1c7227144c289fd14760eec76386511cee2a5474d846708ca3a4273bc609077619447704e3981be38e41dd8e771cea28da73bce3907760a4406f884f10fa11ec78283bb0daa0ef41d8886908ca119c76a4e3981be38e478289a912d227843288ecd10d22e5c36d8d35082e321c34b8e769c73037c73a8e391d5e3bd476c8a929d5f3bdc73a8eb69c73037c71c86d11cca3aec76b4e658c123adc5c84e398c1221a475b8efc9c571d8c4df87c69bcb26fc3ae4db58d2a03ac6204da392961fba6cccac10e722aea6b1c7c915811a7e38086ff037207cc2e98db483f3117c2058d62833b175463181950e09037e1488d991b462ad451d8ab31bca38e46cf8a3b0d9a2ad4358867502b6288c1dd83651c423d0c3228a871cca1b9437386cd156a1ac433a815b0ce2154c32883bb13fe261c4fe8985138a18241b2846508be3c6c4518a7711fe234c43981f9156238ac55787cd0d3e221c20a819d0702036406f82390c56221426b86010e8a391628684cc9c571ac471586709c731b346cf812115661ac433a8f1f0c4e18ac7178aad1c6f13f43274e2f87763cca6f2ce2f052136a6330857f0ccd368e14886d510d2219422f8f290daa36643048da313b228444cc8a451bca3abc1dd8a1113b221a422f846508ce21947108da91c7207cc46688bd1da222a26f2cda30daa366471b8de5155538de52283bb183a18247108651133228444ec886908be119423388650f0e2f0c7098f1b11462af444388d31c6e39143b14da38daa2194434845f0522368c7954ddf83b219e26d1cd990daa0a446ef8f3b1b460a446cc86d51bbe3cec7a34eaf877621a422f846508ce36a475786810e0239647a7c1f31e97228c4694f4790d2117c7a383bb08ca119c59b8da91b923abc7a588a311a607cc7a6c7050b0a1c027a5c8650b5a2e840f988cd117a3b3a79dc86908be3d347a38f3b0dd93d063ce804b1e193cee35883bb10d221941b28f3b08be1ac46e483bb183a2cdc71081211e36221c7a08f450c9e1e742e7862309ae383a7a0c6b10776307459b8e2108be119c1b28f4b09fa3ae67a0862a9d4304444428601109a132431b4ddf8daa21a422f8d9906ca0a447508f511b46377c7a74da387763ae459b8e211b92368a7a8c86908be0a447a68de51e9f29d44398aa69e9b0eec60e8b371c4221947a788689d430eec432886906ca1ac433a8ea11c422cdc60e8f431e9a3d3e3ff8eb91b92119423385cd1e363c9437f4f4d90d2117c7a3886908be048478f862b1b920eec60e8b371c42119c43283650c9e13f47a58f3b8b5a2e8431e81231e753d2e3c38f4b1c222ae27a5c3bb10e629e4799c85f081238f278fc1a101a6041a750cdc907763ae47508b371c42368e43287ff10d2117c23284671b453a861dd886908be1194233886506ca3c7c75c8e21166e3d0c3228f450f3a36a47578ea11e66173c46686ff115216242d6852a9b5321a422f846508ce0d9420a8f351b520e0a799c88703e6173c3824da39b46228c79a88d31e6538ae2b48e2a9e93209c176833e9e8f274443989b49e8b29c44398a8c9e871ac43138f4181b23cee62183829e6f08e407783849e6b0d9479a4e6598860fba715cb4f10bd36661488d99156a2acc7158e2f90d2219422f8a7710e638a2715ca95147627f44c289c506ca0a4479b8aa10dc21b8c7158aad1e42388471786870caa221c78d8ae51cca219a717c5f914760eec4fe8985138a0d94584884d0c2238bc26b8aaf0ec608dc4df8cc10f8e1f0c2a987f30cca0f944334f3794760eec54a89fd138a19447908e211e6e19f479d8867172e3cfe6218b949e7b1cf439d858d15e52e561b2838307de0fb407181c317293cee4fe8985138a1b947974f3794762a544fe8985138a0d947908e2116123cdc53b887315622d1c4fe8985138a1b9479cc46508ce369c2fb874310993cde5848e211e420d9422f840b1832219c5cb83ed07de08e418881c31b4d368e434846508ce21943ff88a311a6117c1b28f331b5210541c14d998522366436a886908be368c5228a3310e63cb663a8a409b4721a422f846508ce21946d183b91e5a2a7c4be89f5137a2a745398e2110e62a6c3ff8c1d1e4a2b92796c86908be2194794886908ca119c6e48bc31e59368e434845f08ca119c43283651b462a7c4be89f5137a2a7453983bb10e62a6c3ff88a311a638847998f35882a34b2799c1f30b9a1c126d1c86510d2117c34a8f2910d2117c23284670776388459b8dc91d72368a797cf1b1e4b16344434e8f85820fd26ccc36505223c9436a886908ce119422f8d99148a27844b489a9148628dc51983bd01d221cc5208e4d07061bfc20985cc9b3321a422f846508ce0ee46cc8a9f12fa27d44de8a9d14e638844398a9b183a3a3a6ccc3b910d2117c23284671e5e2b2453f88731bf204846cc4f3184720e12797cf231cb23cb260ec365082a3072796c0e907720d947108b37070a08e4743803b007204ca792c2911e4a)) (q (ReplayFast.packedGroup 6 0x8343974f398bee28da747c5b30be13a2629a84cf0a0539a65728f1b1ed1399e3538626974b06540fb4227844e29045d28a331bd7117c5a34ba5844e2e945224cb59262175a5d2ced312d6278c4dd491389ae036430a42279da6244c1138e7d1bd639a2113c9131ade3a3c769847b174a089c65a8ac8844f3b4c63a82271ccd397e0748bf29c5f02c4057882693f711947b442279f1e089c1dd87991f321b747108365166a256c4c58983048638f47178385082a25fc79c80e31cbe219a113cf8f0d9a1b744fd822716da3a227ccce7b04862802744c6cd0dba27ec7444f95943e3e4e10683d309693a261dd8f931f2a090c71e8e890f293e565fa8aa2844f1b741dd8365137227c45428a89184e090c541838501d2089a7c7c6dd0d9a374c4fdc0b5017227ec35587309f1706e40fb4f89834e1cd27bcc4e10a55374e73889ba8e131c246e94f3f806200d44bf86bb0c591c2605a80b90e121cd25d2cac71f162a3479f8c0c92273b4c4898e7d174a39a65638f8915012e965d28f8692273a3c7698f791f1e244c4cb8a0f17fa2b22733c6dd1cce2aa2489ced31cd2244c7694f7f8d56215a738c033006a1d8a6e9c0b501721cca489c3bb06ca2cd43cc86cd0a461bd436e8dd30bee213448982430fba1cec39e8e7b1efe39be01f803b0c75244e1dd83650bee213472686dd122639bc1138e711381089e1dd8e2106ca2cd479c82271eef1fdc4334e6f9cde27e2113c6dd0dca1b9c1dd8e2106ca2cd43cc8f3910ce200411349138bee03a46098615098a162427486a3122624fa6e9c3bb06ca3e547bb8a93152e1aac6e94f978b06376a7bbc6410d763ddc395898313f6179c5a7885a9f2b3e444fb897f1f272fd45494f918c821aec75a4f8f9f162b1a7c6c299052a0c1c1a14f8b9326282c36e8bf5154d374e6e98e3c9ef33a3c63a8f789f0301b449b4f7f86ca37e4726838515f72bec44e4f79958e0d944328f3f0c6e1d9c4264f3f8bee17fc54d8c27154d3a3e7698e8f1ef221ec6f5ce7d1f0e3e2c6f58df91f023dfc5cb88671e7e286a7a1c4e10d0e184279fc9b513da0d9436e8a750d563d0c5398e4d1e7d3e0622f8a1b136a27b41b28b350dba3ce453a8a731e87190c7a14deb9f1639f47c08a7f08be37aa7c0c3651bf22cd460e8b470f32117c4f689b514e2012c7c18f809f1739f41b28ac513a226445048a7d08be102c6fc8c1907060fbc1f68b9710ce08e40e180bf03160c4404988a315ca221447888cb058238240b24f8798ea3e1a7c4c45f1efd3e1e70a8a7c9ef335bc23d887515922b1c65aca911ede32d4516820d0d9a0eec6fc8ac70f322a444cc8a1113b21b9c37286dd15563de443387f710022b0c5728f85153e17dc726888709c216343084f858c861a9c338872d0ade15a42f84f798dba2aac516820d0d9a266450889d906ca11744318f39153e0f4c32186a702b21cb406c85c91ef20e0a65ac3bb0f32266450889d90dea32d27c1c5a30b5614ba65acc1d009637e437386e51f02219c40088a315ca234c71c81f70ba232d409a4f819bb617447bdc58b1c1d3dbe63a8ac69d1f3b4c7b78e8f174a21ea73ec3bb076629fa5d2cba51ef62d1a113c8ad1cfa089a7bdc45f14fe0eec710845f136a27b44ba83650dba3ce47bd8a749eff102c6fd4f7d8d56217a7bdca731eef19047a14ba586ca1bd456289d1141229f41dd845f08162e941c183ef07da2e5c43384890322070c1888ec2974b2b141dd8a7d081638f455c836507063b6406c8a9b0c822e92747c87515922b1c734cf77168d089e57288eb172638841dd83650bee39345ca884d110e39a41b2837f01c60a540b282271d1d3dde7bb8a2d07a6191c106886308ba38843cc83bb133228444ec86cd0dba2aac79c8a9f0d4e3dcc3968abd0b9238f47bcc82708120cbc2584f398dca0d947268f2f16123ce27bbce210776266450889d9183a1b947978ddb0fba2af436e8aab18262a7c7bac6411ee71a9c75a4f6f9ede21a26f5ca7f081637aa7b7c45f10ca3dbc7b8c7f914f93dbe43288751c753db628a8f6b8eda211c31b4f699002219a7b3c7e31ec63d963f0889c9ec71a647b0c41b10a53d7e49188a09e8f32bc6ff889c9da73d1c42780df14a20a4443e88790daa21a452886d508ca119c23d8a5913ca26b44f3896d12de29445178f5f0a4635bc6578f1310ca37fc34987f3149a3d8450b8db707a60b843ec87e714aa294c3e189bf176e04041038ed29ec325b44f2879d135a32bc78986931bfe21940258f411e36376c49085150c6e14b43f3860109d53d7e4328a4b14a227944d6896d195e3c4c34b8693149a20346ed87e71936294a7aec1150c713d6e0f8848c9e8f037c5288a5b1e8e0a427acc74304de1dba6f2cde50f853d5e3118f5589a216442814f538cea3c7c3154f518daa29427a5c67d18853d1e36a8b9110ca117c52488731d151d163a287ea9e7714542954f299a763ca2799c5f7165d3cae1c28e250c313ca63b1875d10521e7c57085009e1717e43084f098a1a3b52782c1ef03321c026eacecb1ba938be3588e2e9dfb0c2414b4ef78d62189a761cf4b03e908ae1158ec29d772294478841706ca3aea763c69b0d3a3b1a77ac7db15593b9e3ed8a3c9dc31ddc3ad4ed98772301a75dcb271dce3aea76bc4fd0c513b5630086369da31f6c5124ecd8052) (q (ReplayFast.packedGroup 6 0x260e33e8c868827135c311437f88be089c1b28ed306fe2f94204898313b228444cc8a8115920eec1c08383047203642098a9f180e038c5168647041a0f4c6b78a91029e17dc0878c4f0c761b942868e76882738841dd8643145a3074209498388be260c53f8a0f132e21c45fe498387760d94204838317f6038c074845f130627b44da8a1b0c8e29c42fb85151d2a36ec31d498387760d94204838301c63c841c08239166a3884438846508ce112442b867d0d5615ec66a895b12c2260c6ec86e11b4d3dce05880ab0a6227c25fdc45f17f62df2795c6e110c92fee35d86bf0d5615ec4bf8b4f14e52f9622f845d06ca2f944ec8a1113322b247c283bb1c4230742098a9f01d20e1411c8c131d2a3caa209c999142227643208a910f3a012c28a852f0a5a168c7cb437f88be089c1b28ed306fe104c4cb8a0f159229fc4388be508122d3c35f85eb0e6a083476c8a2a8827117c22e836507c20eec2098409180e2fec5098a81145a21dc02cc20d07a612e417e8459036206b439a81590bda01625fdc365077610246038e3d08be2fec438870914f2262c51284491ee6083466a8faf8bd61cd25fdc8710e120d941dd8409180e117c1f08b7d0d7e1aac0d88f7314ea11442fc82f905fe2cbc53d87630f8e1f0c2df84d117f53dce5a7802f0062259c72ec20d07a60562209c3bb08be11741b28413180e2f947c24e1394f23e4c51244138776117c22e84150826384c5f28abd1f0a304c33e8e5c9e57376c78d85891cda185272ec45d08be3e140748365070a08e454088771cba2194366872b0e5e17b40f18bf3152139764cc8a1113b20d944068ddb1e3639b472e8f2a9c270eec1b282430f260e143068dae96730d5c25b4b338bf219821bfc45f044e0dfc4cb8a0f15922a746028a7e8aff0344083437f88be089c769857f1ee60dfc5ed83bb06ca2ccc1c1437f8776117c232846708ba102420a841306fe090c3f48365070a2cce06c8e670dba2aaa1bfc40916720eec40e86f50fd228445098abd1f0a048402a8b3315221e740258f831146024c46988f703ee0d0c09b837f1b2115fe1138ed30afe28445ed89f48aff117c1138ed30afe384c7b9ca9f13ee25fc4dd8a729c27117c22e82271da60f847098bdb150221dc7b98a2d041a0f4c25c82fd08b21af408087350e5e399c0a985e502361bca7b9c3bb133227641b283830702219406c82391cce3a845554bdb90e22f6a709c45f08ba2ce47098f730fd23e165408a2d10ee3e4a7b9c3bb06ca0e0c1c0886501b208e47508f849e6f0d5c4204b338bda2cca750c5ff0c7218dc75085ad1e3515fe2048b390afe384e4cc87e912f92ce64ec89bd0fd321c459c457f8afe21941f28413082a0eec1b287e9101a3c6c6ed88b71b52181c30280ef1e6222123f4c45d08be10242bf8f370fd2384a79bca9f143e29cc4388f929c27104c2328467082a102445188c317ca1e1c7098f730a2a3b3a3f4c86508ce16b420a83bb06ca3b3c31b88bf1186180c30088b71e6e22322bfc86507ca104c20a87e90bfe18dc33386610b5a15fc6ed4f7395562af47b98a909f5721c47bf4be590e221623f4c413082a10241dd845f08ca119c1b286f50fd23c6c45188d303ee2f9406c8f85153e27dc4bf8a731ace2a4a5f2c385026208e475047e990ca207440485ad0c7a18dc08886010fd22a7c549887117c91fa61dd87e9070a03647c2c6271d8f1aec3538aaa8fd308e4121888912921fa2113ced3044e39a45208ec7168d3cbe1f682e5843a0b941604ec79482290c7968ec71e5e3ebc51b4f2f935225a44f083650c86285437283bd190e1f8c6978f2e9d8f1b3422f8a33148226a44b489e11f560ef450a86e50dba28e47c28ec7146d3e161068f849f631e2c51e4f8594821f6c3e58a3d147e3dcc7c24fab9f563ebe4d4896913c23eca7d5c9a912d2278437a8c870fc61f8479a8e829dd708841244ee79dce290274ec7f91c5d3a0e77186e11bb539a61138ed31f563ebc741899513aa283477586dd1d3a0ee45158643153a1b9c3728c870fc61a7434d8e689d3b3a0c74e8a0d13aa265436e8fb1077228ac3218fb315393ec650689d5132a3ec47d9c6e51d8d3ec650689950dea2a743218ee514553bae77586dd1f5e3a0c36686e70dca2aa473e8a0d13aa265464387e30cfa1f843ed87cb15762b047d8869d1cd3221c7344eeb9f663bac20b8365190e19541f74eeb9f5e3a0c74eca0d13aa265437a8eeb082e0d941f789fb172e070c74e4fb39f5e3a0c7d94fb58f962b027d9ca0d13aa265464387e30fb61f2c5608fb51f662aea7dacaa90dc23e8a7d9c67d08be29fc50689d5132a1b347d886e51f4d3ec654e8ec10cea3dcc78f820d1f093a0e20b836507761e6464387e3070227ec3f087cb04722d1c79a8365082e3b344318e2f113a3aec47486551d053ebe20b83650dea2b144e8899114120eec71e8e21190e3cd42c688a512961fac7d687b387da1ecc4334fad990e16341dd8f3508ce11946ed86e11d223b7a7d5c22718ea105c56289d1132228241dd8e3d1c42321c43488651e6a16346ed88a51012252c3f54fa988ca119c7108f211d221a246ec4f5d8bee038c7ae4ec79d8e321a7d3c69d0d36376a7d2c10f0c713e8e346868f1bb53e863d6875c9f3f1a246434f9d86ca105c1c180d91f37321c33e86269f1f) (ReplayFast.packedGroup 6 0x25844ad8025189a3cf43ab50299bb22212813c8851c7940962108c06a0473f644c350218812407e33e885290132024454501d8b46175a80dc91f112a013c07484e6a03302fc0b1501790a20e0280ac3dd1e41404e4398858a02300d401886b10c55403e3688869201b198422e890f82b61002216c42d1122243a805c87317bd3cfe0088015002626ac3218f3ea0132e547714f21806200bc7904491873212441cd50078f96008a74fc6d71d3d10ae448890f085540160288132a00700c401984470735400621883fe9fff0ec41564ffd863e0d72698c4671a613fee2fc86129ff321d442c4ff78ffe1b944364ff58b0616146264ff39fe212240ca819118813fc60cd819718813fbe62184869fdb209c24187069fd708f47364fe98dca2e2a7f3c87510b53f9613d8471075d3f8e21080e307053f861228fdf883a0e027eece5910ca21a47e8c96112b600944318317195e3f443804fdb85a61f0a7ecc0150026004433e869318ba26aa7ebc60f07093f56426874b0c213f4e0f687069fa306ec4724291886e0a444b94fcf841a12e27e3c02f00663f1a7e6c1df03b2100a7e5c10f1f93078c0a74fc786b20ad27e2ce1b11b2091a7e1c73b0e7a220a7e0c077005e00cc15882b506360d7a7dfc7e70e761cf45794fbd8a2a31c2412c82505313eee0ac8155039e084a7dcc7710226380a7dbc7db00453ece0758fad89ca137c5794fa98b7a19e27cfc103072d3e76204839a9f37145c28c8ae69f2f11342278080964b216442b844d089e2c9256ac85910ae1d740d88ad49beb10fc6fa4f9588ba10027c9c0e90c293e162f6854e9f07133c2904f1788020be42034ee5839a1cb2186c30d04460afa76fc33d0f32209a766c42503d6123a75ec84907013aee0e9820e9d4f27fc00c801713452bc611e8af09d431cf41b3884c9d2300fc4438e3c9cef0f645eb4e3d8b56384e0e48ae49bb31804286863a97cb036c1b4838296f7189c31481b116f52c7e6c98b1e95ff1e8c029854c924f1cfc57f437f8eb2166a02cc37f082e213c22e82271da60f846ec845310ee01644938e1317ca39dc71e4be5882e0d9476c8be49c27105c37a8df91c4226244e48a011f5a3ea45f28e12924f0f84427845310ee11744938ebd145639de3238643041a0f4c6b784b905fa11640d6814f021e39da741c0190036010a73bca9d0bee1eec5474927882e11942338365190e3b344938e131d761a243238ea713e226e47484e138776321c79a8365082e3b3471086f517fa384c32189f5137a2a0c76f8fad18d5384e5fe8c87082e16341dd8f3506ca3b3471086f5134a277450e8e831f052ff63238641143d249e20b83651d9a38841dd86f5180e249c2f686410f3e20ec4fa89bd0fe63eb4432405997fa089c76983e106fe213c6ec845310ee1c2420b845d1c26016471e4e1397fa0dfc78b8f9297fb089c76983e106fe213c6ec845310ee1c2422e8bfd1c2601645154e1397fa089c76983e106fe213c6ec845310ee117473b8e131ade3a9c7508a1c9cef2ff41138ed307c20dfc4278dd908a621dc22e8e131ade39dc7724f21841a0562772c453143e3a861e9820d0972056417e81ad08b139de64384170cfa0eec73b4e1387c2213c7ca845297fb0dfc20b83651db22ff25fdc6e11785249e4938e2112fa2fea6ecc37f082e089c1b28ed31d42384c76c845f08ba3b9422f846508ce117475d86471bb13aee643868906ca105c76689a513ba3a42709cea106fe105c22f845d044e3b4c75d8f171c2637e47724e1394f221dc7094ebb9d42117c22e82271da63e1475d8ee594fe21dc7724ebb86fe117c22e82271da63e5c6eccea714e221dc6ec4ea78776105c232846706ca1e747108f21190e3b341c186890d36182c307884d1ee63a9c75d87b707e53e5e1bf845f08ca119c7cb8f9f12ea26d44f68e909f2f0dfc7caced3044e21dc38485ed190e19f439a820d12ce01547cb4f859d420dfc78bc4171d930d9476c4ea186fe105c1138ed31e2e3a845f28e3d0c862a741dd8f849c7b28ac5128df9877638f25f2c41706ca1bd41dc8f850c82275c7668df9157627245008be515113a8622f86f51d4229fc53986430c82249c50d4ea188ba1bd443b8ea11f2a3b2477286430c8238844d2896513ba28747d68c871e6a3e0e6358ede9d430d9437a83b91f062a744fa89bd12fa38847d68c87183a2c9c4328edf04723a827c1c6f50c82249c75ec3b9183a321c6fc8a0d13aa26542c68e951bb5249e1dc8749082e20741b28e21190e3b3460e858d1f36012c3ce892710ca3e0c3ce8365082e0e0c06c8c870b1a19f47668e210c563af426b8ddb007e14b2493c79d00963d0440187eb1296249c49285db1a6d3e6e4f889b91bb63a0c5e14f1786fe117c76986f51e2e39f44f689b514fe25d46438df91e6a3b7c7d18fad17853e5e43b87090bda1e7c2a884fb108a0d5c040820b13061cd278bc2271da621dc1bf841708be117478b8f931c263b2471e4f9386fe260c20b83b91cee3e1671e8a969cef0d9473b4f17844e3b4c43b837f08ba2ff47ca8ec91f393b967c98a2a9d930ec41dd84b5041a28aa73bcec9070537667c98a1c9b7700c401a862c97fb3b4c11383b906fe105c1b286f5164e3b346fc8383046e036478b8f9b17f70ee454e89f5137a2a0c5f2cfad10ca321c7728f411f45))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0449d8075211e266c3ed87e7132621dc7e8c987204630e45c88e591fa1423e808887512fe37744c349979ce2262c12187370ef611ec00a801300222e9c3b78293132e264c3f9832f12aa210c41e898710e6422c4cd498f802609b46748c33131d3f1e3d28fc6a11b17b44204ce999d209fa845ce7113161e4c4b0802504861f943f38d350526229447b834306160c2443350899ce2262c01780150026004401982b11f8e09b45d38022a10b40444d54ce9865233a280dc4b5096220d443c4983802a004c0088fc11276404462e898313353f062ff901a9a3b200c43349978f223334292829490730cbc41f44dd89b61cec3ab407992b600941b48367110501d600a8013002225dc4d084dd00ea008c7e08079128d0e4e1368ccc80f339c44c58035005e005400980110ff226dc28a8edf0a16255403bc5c90a9501d603b807500f21bbc22883928f2b0cbc243407980f20e4e0098011002a00cc018839312a613744d08e711316265c4bf8035005e17dc3bd8839130e259c3ca89550a96154428585211b02191c31b85bb12a21b746098d1d12751e56738898b132e25fc2d28015002600444d0877b09ba25dc01780330f2a14544b58ccd04da0ac24b3ce71131617242f6897b09c63cea41cc99712fe00540098011006600c41c9895312ee40cc4b38d0d133501e626e8015002600444cb897f00ee01d401a802f00661bbc22d85f7210a1fcc40189590f861f041fb82d300f221c44c386d51bba18dc606810f0a1625541d7854b04fe20e415a40798026004400a86ef12a613744cb897f00f2215c41d867d0b66259c2b986ab130d4216738898b002a004c00889a10e6e1dec26e8035005e1db4285851512aa152c2f68c39130d420601a802f002a17b42a5883b0b86148280dc6dd0c713c862d185da89bb00c401984dd1e413f2e305884d0182087c45844dd8b4a1ddc738898b132e25fc4bb895b004a3f2c4c9901b12d61e944bd84e30e6e2c8c178823d2102038c07480eb210a161c2c684dd0a62220c843c895009942164b0895b004a221c44e889711060134841c50f0a5942064b0895b004a185430c884b1c361634725889ca0371ddc738898b12c2256c01282430f2a3bbc27284df15f60da41b38883111238d41c4841d083e228271ace711316137c272824312c2256c01280e9203638d4176829895f739c44c5824312c2256c01283851bee03a471a47959ce2262c121896112b600942718b230f2a211c424873d0e76163430a8e4b1bee2bea7e5ce71103a1ea440e801500221ddc4cb897f1ce201dc01a802f00661e9c7e5907b021e0eb4156832f06be029405087f91bba148408f8827130e172432385489f972074738898b00ee00bc019906120f20ab24b3c031005e1b546098ddd0e023f2c4b34997802a00440098977132e266c0098011002a1bbc4a98c0920ff19f462e507d88c623924cbc997006a00c435d862aa0db1b744344997802a004400989a1132e2544377895312ee00d4018898720da266c808893b0d9e41d66178c52a0db408c60449978026004400a86ef12a618244bb8075006200bc4cb815902aa36ec0e7867d04263cfc80acc091335265e738898b0e6e1dec0098011002a1bbc4a989770b4a25844ad8031005e00943218645130e25ec28a8ccd0eda09b418a8997029e043c6ec8cdd0c761b3c36b86d30c0624ec45690111112266c2109050932f01d409f821303a20eba2d2c015002600441d889a10dde254c2d283b712ed169600a8013002216944d589a107621bbc4a983bd12ce0eec4b58e71131600bc019877b0e6e265c322901512f60d6465ec515197a0ab24cbc011002a004c2d289ab13420ec43778953077625ac1de8967132e261c018802f02b236ec0f1867d0daa1c0280ac015002600444d08e7113161cdc3bd802f006619144bd87a70a2a32f415849978c8640522d2c5a5132d400e3498c4c8b4b0ec4018803320da16944c3900320e941ee738898b075e41e61368ba6a0eb0ec40098011002a00cc018839312a60eec4b58e71131625844ad802520ee41d4424884b06d20d9c1b983750ef61d5c309858d09be1a4c34a88891336228480587df004541de22e8b90a007005400980112006254c837899b086e25cc1b290759ce2262c839c73720e317dc426506f881241aa801c409002a004c0089003133641ae34988528b4b18241d88031002a004c008803320d6269c2d28951077a3c82835c3b1006200cc835506d92ee41ae1db8f21873225ba2d2cf210c8e1692834c7410e862222833c67120cb17143e05063837606f44345061863a0d7a82fc79f0ec941761e9820d0961416e1b4884ca0b3102421b8cc112e5415e0e48b648b4b25fc4bd8031005e193432485f70a2a08342d2863aa0ab08143965053879a0e62827c313209d4146112821b0701413e1838486a09b167c2ed4f9d92de00c40198f9ca09714542ec504983c6305a823c0310066411621e839aa08725844ad80250ee21dbc2d68ae5110e1394777823b0b1a39b430850418d12214a81fc5f90d12184a81ec76b0c6d40ee2ea88269bef10746fb5039883a0e04174c2e9090d033e07180cea06f10242005035883e07bc24450338d263022818c2d3080d40be46e8248a05b1084243502b85b21012758c23f1d61392e20f8e4a8a231b9428886369e7b) (ReplayFast.packedGroup 6 0xc44c386cf20fe314a01ac031130e0054009801100ea00bc1e68953052225dc808899b1fb23022018ce7113160054009801100ea00bc4d0877b079a254c1ea895105020a444bb87370b4a25844ad8025006236ec320897b0a2a33343b68315006624ec808899b08422f94828827511c6239c44286011bb22cc460681c7012500ce2ff86dd181900c600a8013002219f435d9014805f00540098011128e0a444bb8e71131600d40178033130e00c430485f700f2254432581f118ba25541988637168a1c12198c0330daa261a018c011002a004c4d58033130e251c148897700ea1694738898b12c20094018893b2022266c1988121079e254c12184210fca1f9c1c483811a6a0da46e54331802a004c008897712a23f64188c6d518a500c600a80130022261c4bb8035006217fc3678c0d12aa331c322907512a100ce148897700ea0054009801112ce24ec18889ab0066254c1ef8f3f0c86266c6dd867d181100ce00a8013002200d40188033073618ac204867d0d76214c4cd43119ce2262c2ff8015002600444a3877f052225dc39b85a512c2256c012807912a2264c1218241047625bc4d08b3112d62bec666876f0a2e0cc4620903f0d161a1c4cd8887113a411c572888312e60c5c1888f9d06da0fb2198ce7113161dfc4b0895b004a03747cd8331062e0a5c096848c95f739c44c5823b048225844ad802504e20a1c57288a91c6a039c7428687110d264e738898b002a004c00889471dde137c272877f0e6e01e44a885ff052225dc2d2896112b60094598896b15f61dbc7ee89931cf23104572868b110d2bee738898b12d617fc00a80130022251c3bf8737166225844ad80251c0604447e0496b822625aa4c9c0dd01ce0a5414981251d1a25ae36f8c4e80f339c44c58015002600444a3877f052225dc39b80750b4a01e24b3ce71131600540098011128e1dfc14889770e6e01d42d28afb12fe259c03cc3cf12a6090c7e38eef164601e24b3c5f71ce2262c32886f5002a004c00889470efe0a444bb87370b4a25444d08b311fa23a4c3b787f31e7a044c088880f12d608ec14a8293024a0cbc19e8e8d1882264c34e8967108221c44cd4f3d9ce2262c2d2829112ee00540098011128e1dfc4d086f50ca225447498fdd0e6e1dbc7e885f71662313c3738f3d03d6203c8214fdd866e09041494f3d9ce2262c00a80130022251c3bf829112ee16944b0895b004a04c409a80e701ba3a342468293062e08ec7cd4e8d9ce2262c4b0895b004a0cdc198828f1d1a3cf2749cfd10bee39c44c58015002600444a3877f0e6e2cc414889770b4a09c4137896b189e3a4c0f281c9026a0a242464e9384e209bc4b585f71ce2262c4b0895b004a2b947cd88ff01ba310430a813109ca07ac74986a292d725844ad802512d53f462fb8e71131600540098011128e1dfc39b8b3112c2256c012863b199a1db4089811104e2380c57284df099a23f42c087b10ab938d6738898b0bee185426f877f0e6e25844ad8025026604dc089811103d6380c14a829704820cc48214c5d8efe14542718c9895f71a9c62e40798b16137c71a807915f53f1e738898b04863bbc4c7c389070a0bcc20f898e9f3b102c7ce4f7f8096420a7afc425132f1a3c429498f9ce2262c4b080250b16137c03c889c93071b8c43446318fa2266a148ce7113160054009801100ea0f2c4a983d312a225844ad80250c6221a44328317052224ec2ff8fc11d4218dc4b5c1130ddf04447cd42919ce2262c00a8013002201d423d83cb12a60f4c4a883d1128e090c2d28e950c623bbc2c58961004a0a44377811320c6337431e8c4f0262145c27380e51ebd18c600a8013002201d41e585a507a20f4c4a8847b0dca1b74373893b052339c44c58015002600444d0873712a6251c121877b12c2256c14886ef0c621dbc433827116c918c63fc86308ddf39c44c580150026004417987e70712266c07490848c6325844ad880f15ca24044018e711316090c777858b004a38443f68393885203941c44291802a004c00889a11ce2262c3bd894712a625844ad802500b230747108e1110cd01d6738898b002a004c00880750dde254c39b829108ba11ac4b9836510d221342fb8631130626aa148c0150022004c738898b00ea0a441c9899310e621dc4cd898720461b543f387e51fb90e4e14880150022004c738898b00ea1f6c3fc907b1336043c43a908f1b3e2192148c0150022004c4d086ef12a601d42d282911336263c4b5839300461fe483d810f1f82219449d86d51efe261a4c7ce711316090c82c885885230a4400a8011002639c44c589a10ef601d43ed89930726251c4cb810f131e0eba1c9ce71131600bc0198fc706b225ec15685150725265e00a8011002639c44d08e950dde254c03a847b0b4a0a044cb87ab1ce2262c12187db13261cdc3bd876f0526422c3f9832f211a261a4cbc0130022005437789531ce2262c2d289d700ea11ec4b0895b04e2265c3b5886720ae21924cbc96112b6009431d863d0c024202148c0150022004c738898b13421dec377895300ea16944b0895b004a42244a382431dde162c4c783af021e3f0449d899721220a444cd8fd112f6145466e84dd0c761b94840c6e70c06380a148c85710b21aac1484fd19ce2262c3ed87e7132642047e85091802200540098e711316)) (q (ReplayFast.packedGroup 6 0x329e33e861299270d9c7984c8b911a0dba148c0b9016642a48508291082627cc64589f70bee18dc285854f0f3e317e63a8a0a8827267c05c80b70152257c28a8c0d0c7a3dac42386030c021fcc3fc880d10d21dc450581c51c06324c41f42919406104c148867d057227fc62f8a129917329c3cf84fd1416322c3fc8f6aa1434284854c0b9016602643bb87851f0627ca850c6d513fe025404b80990dba371405a86cd01721cb435389f70bee1aac509867d0dca1b9c4cf80a912be184426b8c8b0c26214c0cb858b05e6221c5728ce1901e31fe3b98c0f8626219a209ca03052227fc36a8a03052227fc04c80950de21dec85089df18fe104c05c80b710ca2d663f987f9181d104e39b84130eae2d6411b89ff0e6e02dc059823d0486278c854851513e6329c3d28a0b10fe2e9c1ee8ce0a153267c054895f0c6e18f43b88f6b0c06180418a880d17222224853c1c511590a461488708a143280c04a809913fe1bc463f8627082604843bd8737133e02a404b809512be02643ab82f1214237145658a1318721f6c65787e51d2a2e44407806d110e24dc57281c520c6429666e90a38bb21c12565c07100e6217c33a8acb087a3c7a850c737133e02a44af85ff20da3f04641884d0c6e0c5c0898111043e3e6a63fc097012a02644fb85f70c6e322c26b84550c2219fc3388dc498bf1b544cf80a912be32bc61c8e9517221f9c3f2880f1d3e23925acc9e712e7040c31344d38eae21241c242918ef6428450982910fb61dec4cf80b9016602a44af80990cfa15ec35387d113ee281c2fb86130c2225cc26b84e30fe627cc269854885231dec8508a131d2a31fc43d8c5f13ce27bc39b899f017202d4054895f0e5a1b34434886508ba118c23087f31006228c4548a0711860a444f9851519ba1dc47678fb9021e09b45ac89e2852302e4059809905223e0e2a78f830aa10a463bd87370e92267c05c80b30152257c04c80730f4a278c1e087e72146134c2a484d715c21d5c28387e50c4e227406c810313be0a4476644d389a61482851c77b0e6e08ec1378757199a135c64550a198fe27bc39b80b9016621c45058ba7136e142c28a8c8b13e6135c2a787570436428262fcc7f13de1cdc05c80b318be284c4388a0b136e142c28a8c8b13e6135c2a78757047a428262fc37113de02e405a809500e201bc04c884f18121f4422d867d140e1cb436686f310ca21a43f98c5f0cde1f0263fc87510ee31fc50950a18e92267c05c80b501520ae4438872d14161ea436687f9174e26dc140886d13161464230888aa13f239c13a509d999a14544f98ba70f4a282a675c0b7016a33aa84dc4f50f82170c26a509988d6425c0d08aeaa12f0f2c1cb5095887a0ffa849c1af17f2424600f8108a11f0e54846c43908760202245c3091ed104be243848b032204bc0fa508b90a61f8420d889ca113100420381b105f202027dccf6b0c6e18f440688470c02180c7dc4e178c0a385a842c65f166621a42d481c1017e062c18b88a3115a2b9446588891cfe058c841c36b109942063688c830c2213942718b3310d2396437f81c1062e2bba83fc85719aa41ee21f88589b4b199c32f81c1031e369283ac8cb02c541662fc884ca0af17b4320872aa093105c213846911f622722e5cdff0dfe1c042e5819311c9411e42990438df21222813c867172e418c1858ae4a04717b443b8734a02b25944ee88a4a02301b44a687eaa00b1d3475e4fa99f5219d27ecc9df0032006c00b89508ba7174c34889869fa307bc34a87009f8f06b408347f58fea29527cec53f17f13e5e19d88e49dab12fc76a4b2590be1024247401180222c926fac0111be92c7e0088b1e9e7f00447cb4e8380223a0a5b6c01116d92b560088ad496f700445bd4e49802239225dbc011176d37460088dd0813b004404e4d79802235e204dc0110135010e00880429a2b004468a409f8022027a022c0110089011e008804699af004466b4cd580223352665c011199530160088c0497eb00445fa4b4f80222d3a6b3c0111acd2c1e0088b06810300440404f3d836206942014e938a0618aa746c6dd10c93a1632281069ce319140a84e358b2215ca709c2fd06bd36ee0d1817e998f0b7c1804c5d802201140218b2910ea268c1e58b45a0ee0eba57dc2f705ad2bc61e584b29377111c80949938b42384a4c7c0111375262e373846310d9261e36a86fe92ff139426f8af092f72124060886510ce1db43b784bf044a25de189902692e7214c4328867032e0bcc308858b114a252c3f58fd506f2072442480c107c61db43b785ab044a0c4c04988a692df2cc428b896b8aba13324b0c73700ea256c4b049678c7616ac31c49619c062b9414982ed110d256e1388e790edd1bbe0898639037a04c22d2c639209204c2148c283051e1dc43b7813702660c2c0dc86ee80eb090411d8af2806308f41b38384805f0f441d740258dba385200ac1d5023d004e36e8c46802339c44c585a5052225dc0098011002a01d401783cd12a626841ea8951006225fc07483310ef60a0439b896112b600942fb8b310c2a139427184df131e08f44b3841f1fe6308c0f58be5091e044c442830915c9259e4b0895b004a22744438883112e04448024331883a09141c440798a2a00d62ff86cf0c6d00c60088015002600d449d8075005e0f544a8829112ee) (q (ReplayFast.packedGroup 6 0x282c43b80b9016e02d44298409108212dc86bc7f321ab1174433505d82d2434c86489ef00e6284c4cf80b70152257c42982f308123fc444e88a913f627ac235905c982301cc50990d3133e02a44af8c1114163fa4429886510d218e41798ff1100207144724c11a19227bc0398a1310ee02dc05a8853182221a2869c0731426434634d90cf8b163132864c073142605a4814864713e617dc86690852191433621290cb8d3a214a864c5f719b643244cf80a9171a3fbc45450c982d240a432389f3141e336c0398a1302421bd4054895f112a2334498889d03ea42ec1e0804d0f0a145429787e31e4142ee21182ed091d421634d84e10c2140a61488a0e99b7118c66d4f97816a02cc037815902ae03440854335866a3e5a74bc0ed03ea06f47654c8581b2053a384cfd509d105a60b480b9016e02d474b8a0b0e121cc44bdc6cd19011c2630481690e12193474b8a0b0bee19f44cf80b9016e02a44af86130c2221144208777190a1fcc4bd884c9d2f01cc50981690bee277c05c80b50152257c85f908513ce3a5c4f787e318ea1b34398867d10a61f842128887205142164ef85f700e6284c85f8b8d02d2267c05c80b50152257c60987e30cfa1a7434d88870e622b94366880110c93a5e4ef85f700e6284c50790bf171a18240b487090c9a148c37a80b9016a3a5c36687310cfa214c3f082f31fe21fe43c090849d2f02dc05a886908ba0f2c25c4169941e277c0b483c31d2e27ba412d027091105a62fb8b8d13be3a5c4f785f7217e40a430482910c9a148c4ef85f700e6284c85f8e9710f627bc41281690d361a744cf80b9016e02a404b809512be0264490888708460bb43f382f1090e280c230879f115a20fc3f990bb0f0e278c5af8f07218b03a41c450bb909217dc4cf895f0eda1dbc28b822509d2222406086149d2f01cc50981690d361a742fb89df0c12267c054895f10ee282c1488b8d0c9a148c3c090bb10023a5c85fc1130dce18e285dc07314261bd443286e70fc642164cf80a912be01b4443893715ca40742458826904b17dc5c688249d3316bc74c482593be01cc509902513ce11ec2fb884d104a21ea749c99f015211842318ae4904b1824148864d190a01cc50989df02d21a6c34e85f7133e02e405b80a912be20fc3f98867131611844568ae5110e1f9c5018b5f0eb6278c26b87871eb21d0430a80dd1111072e12c839a82d33a4c2fb89df00e6284c054895f104a282c43b89ef0c260374073861110a62ddc2c582f31122221c4658169039640a64cf80a91d2a2b947f7c461101e219a0e5c1130dce418c23181ca904b17dc4ef8073142602a44af86130c22304c42980e709ae162c4f382f30fb601b450189290ec61d6c11b825f0eee278c7f78515009618ec297812710493fbe3bb84e9098a12fc6514e939d2621dc5058ec38dba31d2749c6dd0bee3b0c501899f0152257c7494ec380e602d4328857b0172026404a86f30e5a17dc304864d10f61e7c6fe86109d27184c308886509be4212712c865188e1fcc5038c738f86317e2b890ba984704241cd4acb8846121a097c7f7118d01ce05a90bf01723a4c507887118be1b343968a0b012e025404c86dd1b8a38945018c73025e27dc32186710ae201ca097ce93016a42fc05c8a0f10e2317c366872d012a025c04c86dd1b8a38945018a0b0dca1b9c43a89ef0dea267c054895f0bee2b2c0978409118e27ac21e8f07076e308c09086471d8627cc23084e31d422b9445686151182038c08a902898473a4c43a89ef141e026404b809510e2317c36e8dc51c4a2b2c05a90bf01721b343968a03141604bc46389eb087a3c1c1db84090c12267c054895f13be19345f280e9178e148c1c4897f1fde308a861c5710ce13fbe2fb899f0152257c4f9864713be04440748c130c2a0e2401884df12fe090c4428195112e014409b4e93a17e215a565d0bf10bd04be85f885f1002218c2d780b5217e02e4366872d14061e2c43a89ef0dea267c054840915960484323864313e627dc37390c309c617dc45483c10c2a2254466804d025e208c2984acba17e277c1e18fee80e702d485f80b90e5a01cc3208acb1d25389605a90bf0172317c366872d10ea27bc71289f70c8619d40ad90c510be102486487f310c61f0c15b83fb07e227aa864c0970132231c4f583fb218f20643e150c58ce2026465f8acb0c55389662f86cd10ea27bc50590c5140e1fdc05a90bf01721cb404b80950132217c20488c713d610f478383b71c4a277c3238be913e543164f790c51bd627aa862d0bf10be10243d78749016a02e4366872d109e1bd44cf80a9012e025404c843d1e0e0edc3c08e2513be191c4f986e70dca430c761846115ca22a44568901119a2cec862848f067a14543b687730e8609d2862c1f500ce01a43f74ec3933e02a424384891fe60cd476150c38dca1b9c4cf80a910c620042448ff31d85430646681f49c4b03a45e38e25071142fe355857aa17b14544db50bb85aa24d25e3c3bd180e03a45e350b983ce1c025dcc873177142de17684869fdf20847f750b582fa1012859c95f015222844cf90b304de222269fc4291a7e0e22859c99f0152257c450889d111223a41b382c3045942c632f87b110c942be0c88f819f021762856c9330bb142ae2048388a15305f433c50a18d9a3032798c6dd1b89) (ReplayFast.packedGroup 6 0xe12877c04b077e0a62875c9bf07fd4396054875b140542ce36a8c46a14f00740834b8b8db22e2a7cbc01f02fd174e26b86090152280c03789ff133e01c44af89870ba61b542ea8ed509d2247c3b18f97110608641314f978152280c037875b0ec61e8c15486491f2d42760878ddca097040c757c3db073137561eb83949b1301bc4ff80a914061b542098c3913e61fe427e8d89141533ae1188264965b2cb42a44c7b8c8a189a634c1030c5530d606a8674983f122424783090681279e00e822f19950ae606c8409072d02a64f38099012e02546758f0700de31ec06f89eb18d227bc3a480a914260ae40f3c43710bd02a660f8099012e02546758f0718f6278c1218eef0b161cdc61a89df00de27fc4cf80a912be34d43f387db1d42213444e806d06d2220c49b84bf09ba1db44068e110bb2079c36d8704983f026404b809519d63c1c63d89e30486283c777858b186a277c1de873712b601bc06f884b09860e041c2840905e6039406d90b32096307a63dc099012e02546758f0700de27fc63489ef133e02a44af8c7b1a62375484e8a131d5e32f4454509d87a202dc05a902910d2219422e87f9097221cc505502980de1b544ff4dd580de32dc4ff4c7b80de27fc4f58c7b196f1b645e14c7b941e026404b809519d63c1c03789ff186a277c1de8c7b14261f9c69a828118d227bc4cf80a912be32dc3f2806d114a221c49b88e7182a10248028cbd15ca079c36d870510d2176477985290a4e1d5c3b8823d04e932f64078867062605a263dcc6913de10dc8254c15816e02d41e88c14986b30d44fb8099012e02546758f0700de27fc63486d50bee313c5c88865171a41cc0e2831706ca436a61ac099012e02546758f07141e01bc4ff8749016e02cc03890290c8a27cc36a8c7b07620eec4f18dd5186a086439e8269197937563018c0c986b283c04c8097012a33ac7838c7b07760ec403789ff20521b5432289f31e12048463489ef133e257c4418885112a013478c8dd514262e444cf80b7016a02a422e8f1b186a12c26eac06f13fe02a44af87e71e8d31ee03789ff0132025c04a8ceb1e0e40a436a864513e63c246ea86090242439463d4dd580de27fc36a899f0152257c425836906ce2e444328b8d0c72222418b90a698f701bc4ff86d50132025c04a8ceb1e0e31a44f78749016e02d46ea909d13c6037c12189eb070211ac63d4dd58132025c04a8f07133e01c44af823704d20e041c28219032e375284eca0f016e02cc15a82ad04da4272872cc6907a627ba675cc6913de4394509806f13fe267c054895f21d61a5c34c83cb19d627ac74a8b910fce376a875cc6913de4394509885308120f2c63489ef016e02d487584b0a1db05fc33a50eb80de41dc4ff50e98fca2392872cc6913de111c825c7490572217a7eec01f020d31a603789ff141e15ec3f987f9141631a4407880d133e02a436a829121ca3f74382904b0242193c29185d91262439c454504b80de27fc36a8a0f0af6203440787f914161fcc634829121ca3f74382904b21cf118c5c8504b933e02a44568bd3118224dc8258ece9fbb1dec03789ff133e02a44af81ef03e207a445688a911822274767876b0a2a27cc3d289e307823f72872c06f13fe267c0548f4d03e207a44ef88ad11823b3c28a89f30c8a27dc2fb8db2a1c70bb4179848e9d8b16342c387069d271b6476249e78ef6283a2bdc06f187227fa0b4c7370edd01ce15a82b3045e09a2037ca0f02d227dc03789f30c820a42037ca0f00de279c0398a130af627ac208816913ee1bd4054895f08be3a4a850c19509113a4e14886430912277c0f58b7720da121c2c682ed1dc5279e0b489f7016a02cc1d883c3076e277c4f38c738c8631e22bdc57b141d317e36688648af74284039806f08f621ec40e8a1318e615ec0b489f70dea267c0548097012a026414886430e26277c1e1886510ce262c37286dd08ba118474988a91b8a23fc4798671161e317c429858d0d42019c7668199032a43865f8834098bf02a44af8409084a108c1ff88870fae317c5034c7398e6200c5034c738fe6428450782910e2615ec04b8095013200cc6e28671161e31ca712c68f0d1a221a037c095012e026485089ef1c4a1b746e28a0f05221c4c43b857b00de27ac338867502fa27ac85089ef00e6284c43b8a0b012e02643e58a070ae224d416a90c6a1b7267c0548b6480df01cc5098a0b0af6025c04a807100de02641f087cb140e19d40bf801d21a70b5c8634e2582d227dc85089ef141e0a4432189df0e2621dc50580731426267c0548097012a257c04c886510d22e2c4008e251b8a17fc85f88a90126246c23487e31f46422a712d0a110ee282c2bd86750ce2311c50388650fe6025c04a807100de1f0c71282d7219300740bf4e2582fa3892850c57b017202dc05a87310d9a42846408a0aa14302e405a857b0e6230463668c748af705a44fb86a70af505a62fb90df02d240a40398a13219227bc32389f3171a434c30480a912be304433e869d2142282c1e987e3113a22f486d89eb19d61eec09080b5016601bc0878115029e02ec08550df8dce21a486ec1c50c71436e4af80a9110e267c6ed89fb10d243663738ae499d711ac67550a1a19227bc0b490290c8e27cc30480b920bb21dc8508d56982343244f780731426304437286e720ba)))) (q (q (ReplayFast.packedGroup 6 0x10fc66b515790e241fa85bc5150dba2a12177c2f3216d0ba617782e8a2ab20444098016a2a71f043e3832510223b728a8c77b0f0e28f2844cabd0f262912037c06f2111423e037908ea0ff01bc83f401180de00426fac06f1be92c7e0378b1e9e7f01bc79f4b6d80de2db26e9c06f1ba52b560378ad496f701bc5bd4bb780de2eda6e8c06f1ba100660378018802f01bc00b401b80de006a66bc06f19ad33660378cd899ab01bc66a4c0580de30125fac06f17e9263e037898e969f01bc5a74d6780de359a583c06f160d0156037805480af01bc02b4b1780de2c5a040c06f0101453e179842aa29b162c450514b848a0bcc1c0514980de1acc3578080a28f0f3c8a0c103228109a617f8268a28b0ed45f24edb80de006c76d5143910a221c1b383b2a11b01bc846514180de3e7c1cc8b1f227f0bfc0d88456a27b22dc467513b8daa17dc3498c391a6a1c046058e5910d2418c18b899ea2731594338513780de110421f83f901022c1c2b486769dbb01bc00d8edc9a8b077c6a251358c4e18ac3208502a26701bc35c86bd010144c63578678a25f1f1c3e0832505ad44b60378019002e006c4a1512b80de1ad479f8858a25306bc1cb4577814a0b4c2bb5127804215b416c512580de15a404086ad224705bc33a5121803e047a840cc830cfe17e43fc90809bef07546fb511f846e0c0288ec1a7041d446e0ef9116a233065c443511783ae19d288ac1750809444e16687c29ebb3d7452b511190062952509c7a514253d767ae8a52a20f441c52b510f8f92294a19dc4230676121a886c20d0e65442e3e58a54a033199432f81c32031442607d80d6a20f1f2452a510584da05a2881c739109943ee1ab84baa1cb01bc79b8cd4a1b701bc41e883b06ae17ac66a8b4f10c1426e0ed80d6a09320ec787c5b31e1d045e08b809aa053081478350258e3221027f2c0cb02c53e6e22e84b89ebb1f6c52d4f4f8b820262770c2ff07fd08a611482c08c7f1b9c43481c50c7d3a0e3e88a549cd329f472dc7db14f139265338243146138fe03d86ca9c7b29ac701c7db14cd37de06a817e9bcb1f6c52b4dbf80de005c74147798e6e1de23fac7f514ad1de63b6877f0ef229026c8cd25152a1a245504d878bf608f457a4c438b66163c2f94c3b88aa19ec33881a50b321b2a603c1ad08b52e8e19187c296b301bc00c801b002e266a590c54d0a9e16542834afb80a60ad2509c0530565283e194809780de025a05ac0b5157927fe21089fe80b30dc402c4a0b850239a2501c3bd180d037e1b880de902f01bc0d08080902b205405288168d3f372434f49ff8852412202cc28100b101d6015807492ff00ac4bf49f3807e3e6a113c371044d27be01e8e0293c7157c84d49df878640924cfc0ad1e9d0ece1d98df6932717146c3495f8f3a364249ac73f1875244e3c18fbc8ec302c44c945d3807e38f22dac3d11fc908ae173822a8af70c8472d441384622bea148c54d0b6a154205cc7db14f902de0378019002e006c4d340b59b7e2b0a00ac0d5002902ce71f8ac0815303dc06b409980de2e8a04bc0191c9102566ee8a9e80e3098c3b1406f8152280c20989f30af60a4404c8097012a1d84783806f076e283a037c9350522026404b80950ec23c1c4cf80b5016601c4814891310960da405b8a0b13de0e2406c80e913be01bc0a783d513c6098c19e848f12be174c308406f80de42744ff40b780de27fc05c80b7107e27de3f98c38922740a45ac8a130152280c3ad84d7122619f462649ef903a2d645098291081211ec87d499f815237b4501495f8432182c04c8097012a1d8478380e3052201bc4ff899f12be07a437c86371eba22fc28b88849227026404b80950ec23c1c11b8c4285230a44507485d886e2172148c41313e602a4501829113c61e8c4898935964227da489c0a91406104c4f9829113c61e8c4f7806f13fe244c5098935141630563fc8c38922701bc4ff86931225281e11b89eb89ae1d92489c099012e02543b08f07190e27ac62b8c1485230a444898b591425244e14889ef126a282c48989eb05021d840378ed2926b02e405b88731089244e1f0881d05220a043b080a91406025c04c88191226379450349138ff21e6403789ff188e219c6198b8b0db609c486d42918132025c140841313e602a4501879f103202a4501841313e601bc4ff879f14161d848598291140e14fc5ba47618ec202a4501841313e615ee3cf8a0b0ff215ea3b0ca0f122627bc20989f30152280c037829121ca13f427889f71dc2192c2fb893507b209643b04ee1941e27dc48989ef00de27fc05a80b30522192c1ec80f5213a053a6c4c0d9072d2c860548a0308262c825acc41313e602a4501875b220613f44fb4913922602a4501841313e613f47708d88922711ec03789ff017202dc489887d16b230e2489c0a91406104c4f989130f3e282c23d806f13fe43ec36a87f9087a21ac4f54913941e27dc03789ff082627cc05c80b5016617dc14886d51bba192c31b810f079e142c2a58913029d1d860548a030ec2244c1cc51038152280c03789ff0d2637f46265101803a096466550ff92022b92621cc43070143f643f8856a1f701bc43f8858960307a4580502981521d745014413941e02a450187852052104a87cd0630b9543de36886830dfd43d61c0838921e70da407750f181b6) (ReplayFast.packedGroup 6 0x49948f44f5b85b600847ad926f0eb249dc00c817b03be19cc65f856905aa14043e1879f103149de1939275859e08d2937cf5b05b6115493781df22c949ce5628d63157549be339817b22c93d6e16d926f0eb23d6c65f8ba30032077c5d19117003149c643488670ff248aa5d1c32b17453d6e7ad927303be49c2939c67302de49c600c8099064608d2937c0210a0e115403e8f5aa49321dc4204f5b9eb6491e0ef81d70ce53d6e00e924685b73d6c92482db0a7e028c00e8fa924ca189a936c0df14de49ae53387d114d149a692a810504aa0202932c1a102fd0b6e0518f5b014a0074932875924d216f42e287c105b549a66ad80a3014a007416dcfa902fe01ec16d921ca36b1eb48b583d1046a46d415652679da629ba932c0a31eb6008400e850300fa05fc7d4524b8a7e189a5e8c36517a149267ad80a50146008422e84d724961d6492485610ade16cc2de85010a7e1e8c3cf847924aa4964931d2570e5612843965261872a0e6c1e7911ca4bf05540ab81a7021549762fb8a9aa4b71cfc54c524f8f962aba924cf5b2496028c05284790eb2117426b92490ce21ba42e287c1249e1e8c27d925524ae49665a7885ea4af48947699250a4ab45f4929c3cb072949462fb8a60a49f0084280916b046a01fc16d524981463d6c9258021003a1e7c9248500a49b30cc561520fa41e2a5a925cf5b0146115400e80210a0e492603e924782fe19e27adcfa907fa3d6c3ac921ca48b1d5c9205243a43e4812920cab71512484628a8934a40b1d5c3e88a55048628fa7adc45d16d23d6a24cc49b093221028c0c3d91f3d3d6e90892051f520fe40ba83fd0042117426b87770ce215842b785bf0b66140c29f87a51eb61cac43b9181046e48e27adc08109ae217c22e862708d621f4420832f05f63d6c91ed23b1b4248f491fcd1d158548f64339239246a00ac3e88a05139a29ec7928a549eb7040c84783b11eb548ee5608abb0fa22b227adcd1d14f62abc7ad8a26a473487c4338757246948de4018ac0a46b200c55b520588ba2da4908923500421e7c280859119761d643bb8677240a0ff43f9823504da48a291ad2110042141c22a850500fe16543d286790ce20fe437485c5014a217c235923386b648c643e8840a27731b489d522f872a0e6c1e78108a44f2a449138ac6a45b1b5455a522b8daa2ac2914cc330ee61454545522792262b0a6c1cd83144d488628a8a8ca43f1cdc39f8ab6a42348443ac92210b7a487c33c4fb59f6a2b12910d2110eb24882912d225158e2b0c8598ab4a44b48946b8c867172235c2912ca9b1562488e3498610a44319d490fc3fd243b0ea411a5219997620542e352119f520fe490c856f2421486e36a8ab2a4333ea41fc885f2405485e42f8857086e21fa90ac2790469484e36a8aaca423217c900520f8d262ab2906c39507360f6c084520b8e721d5a904ca9715321f2454d520794b2295c52a8be91495442e8858a56a40b008428085910b2a14742e35203997648066b680b4a21f295c8878a54a3ff2aec56287db159147f622080808a7714ec2ca85008b0b161477151fb8d4e415c32085ed10ee399c88e872ca3f301f400d8017034a47e48fd806f128547ee33e80170036025c6df91f916ee321c1d789a70796254a8fcc1b1035e19f400b801b07420e5c7838c871812250c23589a69f6f3edc4a751f7810215a43e05115a11a44528fac07d00fe1162886c877221947ce3bd8168a3e309c4403c8070edd3ebe43b8faea3df0d348f6c4710971361e5918b090c32361c30851eb960e112435b86ab12c611ac0bd84b3096e0f4c10851e99f5232fc33c51e78c5603641c151e5908220ec18c82f50f420d6a8f1c4ed0a96163c26a5185810245f48c251e185961f1a5f6c5ed17d9477e1b6884ca3bb096c1ce4dcd82ba37326fdc3c11bf5476e0ec84071a8a0be416c51d994d2475e3e58a6aa3ab23140b151d387a60eba8e8c4f70eb5473e02b82aca39b23dc60f51cb84f60eba8e4c62b0276188a8e3c7130e1a188a8e2cd03152d470e1a682aca383046c1d751bf884212228dec3d51ade05428ddc46b080146e65a78860a36f1c4c3888840a36b0d4c16d51b391ba22828d8c7cb147d46be2048b40a35b15c489751aba00e25628d4c1a9041d4136296904d0a61469e15982b105f60d7a8d2c081234713fc31151a19996042403d8264a33f1f44545519d878a012c099519b8fa229128ccc3c500960a528cbc2fb06b9465632191330c4d464e12c8398a32335bc0ab518f84c21d8a8c6cd6f02aa053c3948648a24b1bac892518b90260d3c41f518986360d72404c80b10113de67fa8f78a30f17dc31d518581fe0e5a636c6d50d26214c6368b90a3071a243325181814a02048bf8361060145fe41a8300a2fb11142218080a2f719d43388175205b15a40404f25884240b42448c0905da409c0ca8f24a2f310fc6a05177944e0f0c53d4ebb8e6a3aec395517590b2215c3618f3ea2e70fd41f8836b06da106c20c8af29f4709441ca4e2593f638947d191718ffe3caa7d1c4670fc63e8c454908a9c4b27ec3f18869172e1b8c4548ae51c4a422a168c2d1003145be42f849710ad45b639f8dc0a2d709e43d6516990661cba8b3c40503ae06028b2c4750031458e21a84330101458646981f4a2bf217c8aec44122b710fc040515990b2)) (q (ReplayFast.packedGroup 6 0x76c6df436188ee11ac1b089930d9635840ba867b080a15bc16a91f916b1126e2cc928b211e1b2c008849b10fd35c622e846b10fe35c483dd07b160d35c69128d7124b9264e5839137059a0c02193cc4d1355043616d810d17460c9c88b899303be006a193c2db064e1a9c98444998b8a1bc2193c2db0c36043424c8ba30eb2166433e84d717f214f43d1879f1f3a4c0c35686ab01020c9c983cc4d25c90c9e92a8327260d3e7633487c10b8a206230dc61b1f394c2624c875905b64c0c310845d260e4c243d09270a61730e4532530988ba3b4c5c88a64a60f0e841cc53038eb2166426b8bf90f461e7c33e8c6124aa4a2c43f9302a60b2ddc5395303a2561b2a88bc01f0ae2445a980c6e90e1a1c2c661801aa5ff1ab4040410da502043297ec01124aa21fa97bc5f7153d043616d810d003e134488b52ef9a3a2a62973c85314de2a7c5648a5b145a4a5e1b28a02a51706bc945410d85b6043494b92e6a3af29a48eb8a6ea5cf1a9c22e9270a52f0b6c08684990eb21ddc3d0845d0d4e4b9c2cc8b1f252d4b9e7698d1d14d14a5e35384fd1ade186c31086b308ba135c96692eb04260e7a92bc7cb14d1043624c875905b611745fc8f9d0a8214f43d1879f021a1aac9384c619da6124653092510c2104362cc8491035e1b2c040832724aa042c08680d1041a3182193c87b0e66074488e8479064e0c8c18e830108a603d43fac235013912462cc845d09ae495c3568081252e19f422e84910fe94b96530822714991fd696888670fea321c967529790f61ccc0e8820f08f2491c191831d252d495e3659257251706c41cd5247879e0e626a8c5c50035126697382db093219a494581df1aa21a9c0ef89930de135465fb89930035126697382db0b323a24923853f0a8214f497286a70d661884358914909de12646a84d599c7a29ba6a8cd510146028497d88191c9d354643c8d51065611e46ac9291002e15bc3d4867b06a60f446fb8155186e12ec90ec2f90f8d35661658d59003135465d192f68933452435886a70cfa1e9424c881310223544239912d00324a9c7694d51a5de074497d839f0596487412a8ed314ca29741888a188933354472792fb25de11c479b8499225a125c1cb8ed2a5f7076c0eb80d701353ede00c8fb6a5f3105c2088a48a5ef35447278fb796b2005c7db52f594ce2ddc53c52f1a2fa0e5a973d28125cd4bbe23c887d19870cac66152e785b64b9c358920125ce4bbc29e82db0d621a9c8a486210f4a4bc4941859925e745f484b52f188ba21f497652ef85b6491e2cc8f55248e140a77acef515694bb6628884105f60bf41aa839b25054bae05181d7197e19ea974cc4d152d4b9e22e8b6905b64b965fb8455248f007c88bd1170cf545be6268a9ea22f06940eb817ea1af16443e344a1a11a0e6a16dd28105b645bc8bd82cd21ae1f0a16dd247094213dc16d911b22de1d6427f92811746117433a86711ab6056c0bf856f1286068c42f899b08f22c7c5e88f069ecb22a47b244a1a50245bc9238ba305b6117426b90c325c614fc29e87a309f61e7c88b8d5b128e268401184a110be49642048dfb134d356e6ad8016894311744d5899b013e250c4a389a10bee18443498ea70e5a1cac0f184a1134e10441e08488a5c74b4c96f8500a58f430c4d5809f0bee135c338867525a605fc29f853d033e1cb49635247a2de491c88d9281249719c433a8f55250e492a970ce1514fd491e22a92472516419c5d7c455175e19e296fc07f225d4a2e19587c0a2df0b6c945916ea5bb005c2de90a8a5b72d1c01152d989ea0e8484752a1935631644aa5263961e4aa4338516fa54245bc931845d251b219c68e87f9157d498e22e8b6924c52c7e1e58b1f0729498e16d92a108e20b7c946926309fe1d6433891e9197e16fc2d992a902e6020479b8357092e0c0296bcac124222a3a966cd1d25832a2c51f92c1144d4b0e42986931a0d4ade9618ac8a4c74a84946845d16d24adc3ac8671259a4b4c3cf9262a5ab17d42e3526388ba135c65f85b325a614fc3d19262a5a716442688500a5a32d1c56352cf8ff229aa966d255079616441cc92870ce54b2e536822714b14b268be839aa58f488c75352a1a5024a82962ca6f044e296a961c7cb15894b0628a8c98a5434adc9508478a57f3afc4b252bd94f64aee3e58a7ca35746ac4cd52b994e2244c53e52b7814632fc92352b586ca102c1f752b39a3a2b02958c3651e654766885822723b12cde59b8970a55f347453d52ad82a20f7a946d28d05b64a2e8f4817d25524a2a955c87d10821e9a954ccbf09a2027a724ce49148d4a9e1e589cea51b4a3422e8b6922364a94313853f1eaa19c2952d28723d14a8e8f492871ccd4a860528cbf0ce14a7e06a811ea53b200c561529ba4624a6629e85950bdd4a5e2298300a52b099c1805293802e008a948cfb7133536566ca899a975f006c00b8baf0a0d4a3e6dd885ea51b1154945d2810ce14a2611b82aca50f034c93252859f6a2b22941ced324da291a940c45d16d149fe29e85950a1149f62ca88409eb701f403f845685b73d6c16d911b22c949ee53c842114a549de12a83009eb70b6c88d8019064602647ad875904693d6e5d18f5aa4df0cf453c4f5b9eb6028493b853f24dd49e61058080a4df007493752778142008400e850300fa05fc8f4526f8c4e) (q (ReplayFast.packedGroup 6 0x20626b2d34d1aca380a9a6ca6b190e295a998c17901354a9e57887a8a5372bc4900527784b60e528f0c87b0e62073410740b9a3f602e45404ef7872e0aa41cd4ae395c62ab26bbc5bf197d2bc60868af1261e35dc97587a500fa1644282931b0cf24cd442f8c051afe035491c8cd09aef35dc3d5853f15e24c3c42b8d6710be20a494d84f91dee3cfc0d68451175f0be43e14af19aee043426b91e1175e16645fb862122924b649758357268245f493b882915e149de9a08e4f254d2ebe8f08d7709ae2ebc6ef856908aa3d54975853f266220b43df934b268249dc313534b840a408a93bc10501fa45f4040927701354cc66bb8baf1bbe3d5429f856925d6115426b93450cea189c3759341020a03f499c4baf9aee2ebc97587a500fa01fc2c8933126354cfe20b83f2975f35dc99f87f3102620445d78c5f24954d261d883aea67f35dc3d5853d0a7e478494d84f9267e1f0a93ccf3724f14cfe31393350ade4cb499d82c705ea0bdc896924924aa3b4a996c2d10f854a6e22a87c0a3c335dc26b929b0b322fdc310914925b2140c975853d267e4cb48f0866d0f7e4d049a4809b023a035a9a4c255046a0e8c1cc51e1a3c2026c0bc867b268f077406b532d90fa4cb299fc87d265a204c8aa88110032266c4d38947128626844d1933f08220f0422f9046a65b35ac420529b9aee4cb497587a500fa01fc2c88505263619e499a8ddf1afe00748aa87c505ae189c052834f236e4a6a994cddf0ad202849a2867503ba1bac06b932924654d160b7817926734ca4040532d9aee1eac29f933309f2189c99a932d26721fcc3df882918be13e43bb8675263e205c069809b268a3b4c985534584aa08d41369343118e05a45335343987229da99cc4d726561b34375933926833b4c5338a311c923bba996cd770f5614fc9998627266a15bc27c924b0d9a4cb499fc813267b44b470a80b6a65b1f0c99c82d126760b1c9968b58a677020416b80fb01394ce608280fd0102393c99bc9a71c2a250a99ac671264219e2999c50708aa01f403f8671266319e46bf932f803a44ba996c0171dba44b476d8f07129e4be46fc532b8cea492c40b80d32653393c04d5327981a2a42951caaf26262e426bbcd77261e4a8c98e52e1a5c229b2992d1e91dee4c860ec9286a5471b34936c86910ca359c99052398f560f34829829f075d35de91c8d7724da14fc29e92d90dd64a8c96c86eb0dd232fc283867900fa1b349809323250721dc1a88c80a4db48e46bb92d9021a140c03e807f0dd232fc37586cd0f5619e46bf9301003a0d3c13d82dd228f319c1964d77a4720434992853f0a7a1e94366932709f249b46bb9283228e25ca936d26d265135de94189d31af235dc1d7822f073218840828d7f23d14ca6434886522220f2c990532797ee141c22a867900fa01fc6bf8df703b2007437880a50b8a09fc91983af07964a0a992c6cd09ae1ddc281857925d94c8e43488652643200c98952eda43e3dcc4348865246a1d5c01582f1253a1f444e68a69155e3a546578ddaa4734bb498d87a5247221dc96c931ea4734c6c61d84f9250645f41e592390c420e5a98fc53f0a7a1caa976d2ed25b24c76338923908a947ee533845f14f135464b986711aa247ea976d31b187614f443e92390cfa4bb298dcf550a064c662cc8670a5db18848a492ed07fa4c5e537845f15014c5640188c6a62729a422f8a7aa623090c52d530f8d622fda986c35110814c0600b817ea5b31a9c5fb52398ce2492c6a8c0a3197d330e54b920f1899186e54c906b155d126e121920a87fb4bd442987d119910c463fc8310873f2a346378abe8623200c55f42db8dd2171a086c10d05b60ff458386ab087e2164188846b10fd0c46188810d1aa2186c24d875905b60ff435b86ab09ee13c400f845d09ae1ddc3d08d671ade084c96c864902160e7c96643fd8622126c3ac810d1aa20b6c1fe84f10cfa117423592d9240e4b4460492ae87fb126c3ac810d0622354430d84cf09a20b6c2cc92390d5a0204980867b07fa0fe41808837198548e624d82db0b3204341888d5109ee0084365807b02ea06c4815c4752055126e08683111aa20b6c24d92390d6248026a8c4d10f8e2e8c57083fd0cf6077c6a8523985b6126c33e84d7223f3134904449b8622134408682db0936452498482db0936452418884ef0f560d5426b810d09a211743bb92810cf648e41fe83f9223d4c2616687c6a607304c515449b85b6043418884d10cfa135c940867b07fa2bdc24d4cc3a2fe0c04661882d06c3171c00d431185b6166422e83610d4e0c4493892eb8f421e9428145418daa2aba188c3110a820d8230dc1df25d515063d484fd0f590c46086846b05b60d84358810d0c42150427e86a722921acc30d867d09ae1ddc43e93031ade117423b8213073e0c449665303814a4a646614541821a11ac2a04d718eae253a2a0c2db0b32140c29e854106c2452435886210d661a9c30d810d0cfa135c3bb887d198635c422e847704260e7c91e8311859a1f1c2b780b71d4e0c447ec522598a21f0a6b8d149211a128411b82f704aa10140be8b3d129d0d8616d810d0b32135c5fb8bf90eb21e8c3cf83610d5a02046b8913797460b347cec7c30f8e15bc40c4d718cfa126e22e8c4d25dd0d862cc84d7093635c45d18f9d06c135861fe867a9327) (ReplayFast.packedGroup 6 0x4b949628c4d0d260c4443286cd095a12be7698a64895b14f429a853f021a4d6c98f86730e5a171c9b1819f095a12a4257801701aa02041d7832106014d6e29e853f197e02942de931f0e5a082c10684ad095212bc040830105be0074119811f075d4d5e43d93750e564d363668fb6a61729b498592b2a67729bc532869314c14c2e22f8a7e85a3051c1684db983ba075433942d1814632fc6ef414781720b4474d84ff028e1e843ac810d1b724cec94c92e324aa4d6c3e1932d269a1bc433a52e3a61621f4971533b9d364d5c43b925526b61f0c996934d0cea4cec79b82f906ae1c6425b533b85ae4cec1a891b70c4d4d6e3f9881322aa44b476e8f0700b2219a9abce9b26161f0c996934d0cea1c44313935b016e44b422f8b688e231c4c38892e2a69b4cbc5db82c726014ce60b98674a6171fcc40980b7118e44b26dcc0b905a23a6c27f81470f421e7c3ac8777036a419c94c930b24aa3b4c4b889b113d2297c5188a650daa14544328fb9101e20346dc8ecea617419c43e92c725c747943e152c78fe6434a8e7cc5f0ce9434e9a188c72615419e3758675268a0734414882b0e610b4605c81470f3e4b4c97187c10f8e20446ef82d0a0ab21ec96386430e553a6e2b7906691570b1c0fec3490601051e74d80b90eb2043482a87ad1aca051c1e884ff239e21e480d84b3069a0d4c04088ab03fa3ea486951cf8f5a3e949b991cf26ca45ac1688234828f051c82a8e9b01721d6408687ad1aca13fc9ab861f269a4ce437890658ade419299cc0a30142074c0ee81d91032035c0d99338a69b19d4338856f269a193c1ea937b21a601ec980537b84f60ebc06a80431b1e4cb29bcc6d514c94d5e31393350ade4d5c33a86cd10ca49c47b8845f259d4d5e9a69286828f21ec82a8e9b01721d6408687ad1aca13fc7d293730be249840a3861f0c864b1c38a9357016e00645ac8017225a3c1c22f891d125a268401b9377876e3c929abd2a70cde06cc04082c7068e0c02963c87b0cea1cc40cf91e0828f189c39a911d028e03dc09c83af22d60112930c3cd0729415674d80b90eb2135c29f853d09fa1e8c27d926124aa4b9496290551da629943498c60a0ab1e8c27d875924aa13f4972853d0a7e135c82a92c70d9a1ba42fb861501b218e408786cd10ca1fcc3e0932d0cde035c99bc7f900454b1e29e853f20aa13ec27e8759263e1cb410584af01020c0416382cb1ab64b1a930d37510f61cd439586eb0dd2498497285f70d9a313c30a810f01b21b3443287f30f824cb433780d7266d4c3e17e8458a18f3cd47714d65a5a6140497187c10f8e4a9c03e801d1aca028c40c4e9ba18e02e43ac810d1d364ddc3d683d126ae47d49bc930f0ade1f046be8670a6f3028c050934d103219d43e181dd05f215ec1d75377881213f43d184fb22fa4b9476992c520d6299274dd0c701721d6474d87ad26ae47d47d29373261f4c3c8e7c3d1002e09ec2da834d0232473a9b9cfa50dd64d3433a5357a2fa414c2c893349d37431c05c84fd0f4613ec8be92e509ae3e942fb861501b23a6a7d2c56f0dd219c274dc5f70a7e14f482a87a30eb24c3c00e801719d24a9c7d281730cea035c3668e9a9f4b04347d2866f1bee4c7c25183ae9f4b19d406b86cd1f494c3e3fa82d105f24c3a3fac7c3141e1fd440c50558dd64152863c4531eb602e43ac937326ee14043d69053266a06b407e856f08ae0be49ab90c6a6ef135c27e9375a4e24dd422f8a6f14ca31b4530537594e62a048018a76a6e7114c7ad887b01721d649b985010f5a414c30f9335035a040c2b785f11d754dce2298759021a14fc29e931f0e6a1bac37481a908ae3aec17c9247079e1f0c09c8a0f075d4dc65458def1e754dbe1f681c102c94db6176882685830fcc1f7830f05814dae28a8772a6d3108452e5367966a25b29b2c3d11a2922ae0d188aaa6c705fc03e819f0a0214fc29e872ca44700647538b59244626aa9b0cc0d15054cce4938aaea65f01ec0b9930f813a0b5a94dcdc913f949be25984b707ba30da925d1b3048d3b9630a81990c212bc69378a3c817302e49878af12496028c6ef8cbf0ad23d5442f8b4f0a7e14f442b887f0dd63b9433a524b81724c3c94d9333265e217c42b924b0e261b347339335035a15a404082f918ce1f0a997d29b01724c3c283845500fa01fc33c932f02fd4cce94d80b9261e2bc43d3933309f24d7e42b925910fd4d760688042a6674c3c9995325879a472a96cd3250e26215a94dc0b9261e4c743668af11f6f0c444324d6582fe0b442e28676817302e496c8d650dd64c6c33a853f0a7a3b926b2caf1253602e46b286cd0dd21e9c29f8fb725b24a9c22a8fb70c4e319c9add2a70ad24cb43e182c726754a9e3e083250f8d359605c92d90ce2492c22a40b9a5362bc408692a71aca4d6c05180a103ba074c40c935d26be4d5443c86cd0f860be417a84b701714d7e0508f14a6bb1b3472787c30af64d5401780b990d202e470a8e3ca6b72bc494d8d651afa1bc49acc56f0f814d5e16393570139434e00c90d2a6af09dc11a535184f60cb2995ca9f14b6306c5164d6595e24a6c95387a7187613e429f932b0cfa18848a493511aca4d565639353982a2ad29a8c25b20a54d3e12782349ce339c40aa83dd04254d36050881926894cae338856f0c4e492c9958e038142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab2661c693153118c68ec80b924fe14140868ef50eee18c490187a519853f2e91a886499872efc26b90a90a0e15e47e58cbb00fe01f48a98c23177e32ec911887d09ae330c854938b270a48ba9c5c01924ea363c18d8840a70b32ec05292330fe6171433b83fb046a09b49c291f315914e163e8937f98722aba911c0a30142206c9194cc399862af27e5c9ab128e02744a78037125a266c04f809b13461cdc34992230eae17ec2fe80750c32065c4294631a3b2141c2bc80b9177e14140868ef521520dc426b877726e2480c3d28fcb0c62454e90f90a9046e1d5c8a946318eee135c05c8371021a3bd45df90a923b2141c2bc9371240614143d28fcb26e242a43bb91530ce21ba4983863112b14df665e88e4a2a7487c4c48a01152e28f44a78ab726d248d410c886520e21b9c06091f113e624d27e5c3e11976454c4d5894f123a24b44cd8737189a17dc3ab869d0c2a09047e5889ca40702e40868ef523b22efc854920325214dc60bd86eb0ce54da65bc8a96a4eb49d400c52a198ce1f028ecc0b9021a3bd45df84d723b21e7c280807d00fe4a849b891f70fe64df2950c0b9021a3bd48ec90a90eb21e7c33886cd0dd21bac950930780320b3c13e8234984710c473b8c22a3b302e45df810d1dea42a426b92a90f5a14045b18595260e4c54913929f24561f2c8ec53159976027c97e530790f61cac36686e91f6e4bf63e092a710314aa63ac84fb211a10040ba922e9deb164422a908d0eb20ffc20084a102fa205c16682c9255136e66dc811e9af702946bd4e9f81464a1a63ed2a71d3631f264ecef5156104fe5638693156102e605c8759027e32743588bf90f461e7c35586b10cfa135c63086ab0b324bf264ec13f0b3202e43ac84d70eee32743cf87a117f2188474f52f996ee29fa74fc67d22921a9c1708f7325f2495476989711362297c5378a6510a630e45c886d5101e172e74f85caa5f34c1c97c8d64a60f29bc5408dcf15694be662b839a993b04fc33e80b90eb2043426b877725f22fe43d691490d4e21e49838353193a315c1e884b2a60f327462b92611ac94be62cc867d0eb2135c27e87a322de4c1c2488b7724aa4b366268a72a54b2a1c6378aae9acb214c97c8a471812297264ecac7156a32745484881a5f24da4523413f910202e409f885710be4a943bb8d65259a13fc79f8b4f10fe1e849c552d994d2484452f52cda54a4b4c9bf8d67028f4a8c0a39251262a17dc5394147828e4b6498a92cd14bd4b669668a709acb220405c813f10ae217c952875909ae1ddc43888750f5a359496c86710aa632fc1888f7310ce21949c293129acb1d64969850119a24cd48294881817204fc42b885f254a1d640868777271e1e846b284ff11014e565368ac51bd629fa440c85710be2d3c43f93731d360a044409393936227a452f8a6b225a1fe428a83031ed61b943738be70ee6427e0498743213d220642b885f169e21fc9b98880a6f70adc9124881969e3cfc74d828108123e1c36686751b76068c980937b0176020416383b105c21f0c3f988c7136a29c45248be7110233029c8cf7110c94e3e42b885f254a1d6426b87770f5a20a44388cb10f8616442b792d305f23cfc5db81a30cea3dcc7698a5f146225c436686f1036a30347b68f090a2a211c301880d271b27bc3b852a58812213c26b865109fa1e8c27d879f1e7e2d3c43f92cb0dea4b949ba87f9236b4dd46d090c7146249445238a5d189a306c772833d13163b7c2478ff503ea2c0c35150c7844e0b464638a48828f299498a8a76827f02e409f87a10f3e0b440a387590eee46d427f90c7254a49549c5ced314d2297c53285150daa200c7b552cd8daa3032952d2a31006434a863c77709ae1d643cf87a109fe4e34941877709ae1e7c3d086510eb213fc9c692a510ee11ec37a86091ee6431c48c92cd10d2190c10686cd0e5d2466401873f126a30cc432803f062616ac0e488a3123211a45f38a3500b2292a863cf73131a29a45618a3f1516295471083bb0a2a321c2958587218d4a963d0879f09ae1ddc9c58643254a189a9c6d25527064e2e96089351a3a4e2628a938794be117c5385385926a30cc401873f1a3a09b43de81c906260adc1118235013e02ec28a897913e54e0e3218972a703065424751b5817204fc3cf814709ae4b4c8da937198564a7a9adcc5915394a7e432880323b32b0c55790031531186e30d8ac2a36b02e409f879f0a0216541688147236a21dc6ab86cd0dd24762941ca6d14864acc02c8a58a3b34a0c8ec51e998ce49228ecc019002e4a828dad2d30ce2415636693229d1f025c6df83ae9b0745f46ea44ada3b24b120a0d11d0e5d04fe168814701721d6408684ad26b64e0427f8e8f07a2360c952862720aa21e4327813f023205048f791b526c94156321929f23d1360e05c810d0eb2051c16884ad26b64e0427f8e8f163e0c4426b87770ca216d401791e904da0a848b58045250e0b7c0b9862701020b841808409250a21946c1922b18664dc49994d838c121bd43218f73244e481c429858d20aa4e0c1de8d82a7074afc8635055986629a2747c31121a6219436690551d1e19c29c0d2d326ff0c449becc5f0ce14dd6535822714ad4d8e534822714a94d6e25687aca6af035402144ad85a2051c05c875909ae14fc29e84fd0f4613ec40a935724aa) (ReplayFast.packedGroup 6 0x1eac29e8d94a46332ec33786309b2b135c918859122ba48c43378407059a0b4c3df8081086a06b46ca932925b94c4663391f68feb186c16780b9021a1fd2388c61b059e02e40868e9b0e221e846bc9307a4621644931d2310cde18c43668407059a0b4c04081ad24c64d1c96e526398ea008a388c61b059e02e408687110feb1b343fa92a09af34bf43fac66f08011c4630d82cf017204343fa879f2462164433792d30c6248c433784070e220b340ee809b010206b406b4711a46219bc20382cd05a61efc04092dd086a06b46bc87110c4d48c633c922587f61f1a3fac61b059e02e408687ad0a7e14f427d915d1d364bf433786311d36101c1668081086a06a40d6887b0e6a35e49a386f08c370b3c05c810d0ce219d48bd85910ade0b3430d92eb07fe0b340bd8b0f05fe1fd230dc61b0a760b3c05c917b059a19d40bd86710ade043426b83ff161e0bfc6ca8d8b1b1e00626cac953129e251c1218eee8c370b3c05c87590c361e84338856f0cea05ec8bd82cd161e1fd230dc0b9059e45ec166810d07fe0b3c05c86710ade19d40bd917b059a1f0c507875926220b84587843322a6269c4cd861b0f3e1fd230dc92d006e14ec4a987c30fe61d243d787ad103a48942308c0910ca07242c687eb128a3a5445442cf9b2a2074931861b0172043426b877724621b3471886791bbe0b3c42793070f4a4bac282857910be30146fa83fb105220d49cb80192737167490f88691ee649043ab82f110ca43fe18b8803139a29ec3f6846321fd4e5e13b832ca60f48c430d853b0eee1b3426b9306a63733dc5605307a43e21947e591110eae090c92fc803147d0b3e05c92311c62377c3668d9524c6086430d810d09ae1ddc92f87a526360ffc16780190dd24c1a2e5d21f1ee6490443287570fa20c5c3f388510056273454585cb155d4c6e6ca925f25d6165403f861b0f4a14ec05c92311c6219e40ba86cd24c6086426b877708b60d648f4d1e9260f480c7b992410fa21f9c4e6898d15162abc66e8f09181a3d1c0648882a4bf186c29d92310eee1b3426b923ca463365405c92630c3614ec08684d70eee4c6c9cb87a505920ffc21f82ff086648f4918826d22a548f690f8fcb240a48e66dc8756a463487c91e88630edd365630d920110be043405c861b24c648c47188ddf0cf2480440a87a907f6485c374801904ee36549835231a4724e5a30dc0b90a76135c3bb875924c6007430d87a10f3e35bc918915710be10fc2208bb725a619e41fd823504da19241d183ad24be4e2e61992c0a4631d64931861b0f421e7c05c853b021a1ddc9c58e310cf2377c9cd82c907fe0bf421993070b6e17143749230a73705d426b8bb727354e7e3669398a7371b349cc9306a7174e5c164915307fe09b4219939b271630cc545939d8a2a30344238770a73730cc560538b9b4230cc52a8a05139a26345618a8b14f61454792927590c61dca30dc0b924c61d64086861b242e217c21f93970dd21bac983461b8eb2135c30d87a327164e5c3668e310cf2377c0ba808109fe45ac93a93998dd24a7a9cbc6710cea16449c7c17501014e2e8b591528c371d643d684fd09f64d343d687770cea05d404082c922a60ffc1368409086621ec98f831116fe186a931c0b924c61b3471890a919ee25629a4c043008a4d229c2caed01014c4605c8aed22f54aee5879290a55337d4430523985920ffc21f9200a3571f2453c5153859208d278cc4212575126e4a9894f128e126c4ac4ef5853e0cb26dcd31114893656153832c9a0b2e0c4be4c2390ee355a09fc13f1535272e16480808c630b54203453b8172043429d86310b3218848a48677a11a34142504631817214ec26b86310a7e187c33b8f552152272c6114d7188624602611c7770f56365490f8c23046e09446b84c2398461eaa6caccbb129e1cdc3ab823718473abc32749cb8a7618c429f80b90c3e19dc7aa90a9021a4e0c6dc923892a329e43e88a7a8cef1d6427f84a08c6318c429d862701fa041406c897301722efc0868951139616443388d79017214ec0868bbf12e6189c08280fd0c6203644a889cb0b2219c48988c3709f2015c3d58ddf0b2a19dc12891530b8a36e46118bd5072a0aac9554c238f5610c41c692ab05420eba4e5d08d01020ffc16482cd1b29254633b87770eb213f427f87a1176e423c84682e107620ffc16482cd1342255401b891d125a266c4d1926312a2251c4ac86cd0e7e012c8ce8f471e3247c44e581368cef308c27f908d01020ffc16682c9235518c629d80b9177e0434313867701fa25cc77a86311eaa1eac02b931b1bbe1ba48a9809d079a3a3a8a9c25100320b3c13b834f07fe0e3415646318c4e03f408284f90c613bd633b80fd020a308e3d384f9211a02041ff82c9252119de07e810509fe18c6846808107fe0b34164895924c61b3467b453b8172043429d859917ee2fe4846840102fa4aa229dc6310a7e192408680b91dea42a4318853f0a0a140403e875900fe14ec26b8777184619dc8a9937192aa48444ac5153a6e2454c3385223873605341ca52039586484454851538dd21c4c9c54677a15232ec3e389ab254217dc36686150cee03641fd839a9847193428e90a918461eb41ed8eaf0296454c90189a112aa008c5f48958a4074dc440a82db0032476613b9274a2a732ec953804506be)) (q (ReplayFast.packedGroup 6 0xb6c38f84f1247214ec03d83fd0eb21c342cc867d09ae30f48b78f1903fa0c9e193817b26a2026a193c019064d1c7e1fe82a30b3201ec36582db0e1a19f408684d725a614043d69309003e205478b92c702f61c7c78c916e8e3f133c03d859922c64a3c1a9801b0b8e1c7c994c721096d3c66429910b1e320d2a16dc75907fa1c3415185990f3e4b4c28084cf0cf606940bd808105b610fc42c88331052126c8bf52c78eb24234917434b94aa302453d42db87fa1e7c96982a30b321c34280867b034a020498487590cfa135c3bb916f05b61fcc1a58c6f189a2a0a1a5cc4d15310b6e1fe82a30b321c3433d81a50d9602040bd84cf0cfa0d2c16d801b058a0d8662b830085b7179416d434b906e0d2c1b0523d8e6e2f9a2e5d34115590ff615186b1021a0ff499487a709de02e42e59200a4734e64984449b858a0d821fec2a30d624ca435391490c42166433e84d70eee126c91c84ef247a487c90183fd24821f443ab8aaf14f608dc61c8c090942444291ec4d115c24c24963523985461ac499486a70b32043426b8777017214ec97585cb243e48f490992432471172e8a482cd273d126e15186b126521a9c8a4870d0cfa043426b877709361344277867b0f564e8490192410fa22abc36a85cb17214e861ab8af719620be4937449ba6520a8c8a48599021a135c3bb80b90a764bac8b1826708020ffc0be82c90935099e8b182cd19ea099c9c2532985461ac433e810d0eee13f427b80b926524e7c9018c5707fd4e7e8a487c7273319b478b538586ae458c180532989ee1a9c8a4859905920b34037817d12b2268c94fc6d519ed49b68b184029aff2ad45328b7714ed25ee5568afd15611c361518d7f12f64e6433e84d7223e0a8c38693990d9a04349369323273225ec151870d0d5635ec0868599270a0084278926d05be1d645838b4f06020d4c3d6526d960e19ac78b497b85461c3458393990cd604343668f1724d91c366bf870d27321b3426b929e8e1b1c349cc934c8e1b0a8c2cc86ad01021c2c386938526520d2c4bd4d7fa7320a8c358939f270a1a9c27784f70eee35fa9cfc10d054619ac78b91488b97480c2e58852a73732c442c5399a70a2b849c5c7f318bd4e16151866b0b32043403780b8a6a30b242035347a4264d063e88aaea6531ba4375801aa5734ae453d52eda33e2a22661ccc3155d4a3e3ac84f503fb458c0fe8080859f0d4425b42a3859e13441518670a49b1f44909518d8fa24c5a8b4ca3d1512383c5124dbba2d21cb23facc3326250a8e16784d1003e1fd415186791bbe4a3a6caca7914f61f2453e4d7f89ae1b345b492ed2406172c2c6885287470d3c9a842a3859e13443fa8711021a0a8c90084d7021a0b3c3fa84d11bbe1c4433c801f1b7635fc0cf82a320aa365480d83a30f4a0f2c9a04d9590ee1ba425b835100350e8e3d582dd86b20f4425842a38042007c26886791afe01ec16e819f1bbe36ec26b84f109ee0e8c36688150f5a4e7c00d9323069a12c4151832c874713dc010801f09a219e46bf807b05ba067c6ef8dbb09ae4e7c00d905506a212dc258882907460cb23fac7f5059e13448c6867902ea3654276924d0f4d4a665268243146d456e42f84f322b5493640e82cf09a219e40ba87f51b2a213c3888ddf09ae1ddc8c6857909da493421b929922ae1bc2983cb3b04e94a66366939aa49b217c3fa518d859e134433c8175270a1fd26cac4f52709360e43c926e990310cc0fec2c503f91fd63fa82cf09a21c4490082cf09a21c443fa88150cf205d46ef810d09ae13c427b84f50f5a4e7c040801b068e0b149a847f5859e13443888ddf0cf21fd441a882902ea1b3408684d70eee32041fd8d831b2a423427684f3273e006c8a3832d1d0609b43e8924c9b2b1ddc26b8835105204346ca916309da4a626cac6cd10fa48f437493510035360e41a8829003e135c3bb84f109ee1e8427a939f211a006c085832d04da0e8c1d6918d271532060868d9507fe32043668d8309da13cc8f44e839512316454b4d838d9a135c04082c505ee006c374887d1b0613bc94f4d839b061eaa6cacc81106a20a4419810d1b2a1e94741801b1dea020494cc4f324fb1b348f4ccf7228f2a2c62c8a989deb0b1477a83009d07487c36684d70eee1ba495591e9248221943ab823d2221365664086cd0042135c3d5826709da13bc040917f058a4e6400d4c8189ae1d6427b84f5273e020400d82c522fd1fd616784d10cf2377c38887f502ea04347418c8109da020484683ff058a0bd474d801a99031b3408687ab228e006c1a78d9507fe42342ca8c809d070b3c26886791bbe1c443fa84d70eee3a0c3d286cd24793a0e74182cf09a219e46ef87110fea05d436687ab228e006c94c834f190148c63e8920ea28f135c9cf8e9b09e60d540404e9b8b6e17144204e83859e134433c8ddf0e221fd436684d70eee1ba400d8e830f4a48f2741c2cf09a219e40ba810d0f560d3c6ca834f04f6451a6cac2c5064a49f404047f582ea043426b877709e213dc3d084f501024e7c00d82c506961bc46b786cd10ca1fcc420832d236e1c6413683a3075a055c9c547119bbe3a6c953801a8c373a0c52942cf859e02e4086861b0e224c1c3fa471181720b3c30d86cd0fea1c4497585910cf20fec63387c48e231fd408680b9059e186c91887110a76) (ReplayFast.packedGroup 6 0x407c3384d8382ea020416c83fb013a0c642b2867109aa19f4921850b1b063c64988cac318e22b1a97fc9db01724b3612e8762a4332b0c5638be915213a160be8b0f1e2e100433d9149248606c42c986ca93b70a8c4ed87ad01723a143b189bf243205ec20352198ec626fc4ed92cd04c6101c1ff81750cd619bc1b091630b3616dc2f38d7b00313a1615189db01723a140bd8763137e101a4edc9db25093a1696380b905461eb49668263003a26fc1ff840703460d840408e852431493e47585d2a4331024131822f137e1eb440a921900320cb425384a525f2493a742d1490c563a14311524f8622493c961d22d10c9493e42992c3249e04fa97cd2431671486605c877724314b364df82ff250a276c1ff4ae995d2027a963c0b90ec5486618885dd0ac2166c90c92430a1624d49bf4b398e62150c39749db88ba11ac1fe42df937e0b7c13142a396720a8c3d080b913b61d8c13086cd16d21174988817508761002960c3d92309276e4ed938b0f854ab60ed92aca567005c76d4b39854602e459c876304c20964959817b22f619ec2b4847700dd4ace947923f16b2006c8bd924323f23a9c36a9310a55b06bc06b51d38bee1eea59cc2a3251e48fc3d080b916721d8a770c7f31c9d2ce64df87c30f8e1fcc433845d0ad226fc770817b23a619d459c8f3d0d953b864df80191dc14a3e4098fdaa4ff2e8c68d52438d524bfa770cee104c548fe2b788110f81474e0bd82df224945fe78f8406a1f311ac8e942cf88da0b3a151c2a30f3e1e843bb86cd1c7d40ae35386229c7f21944348bc3100628144c68a8b147e3c2428a8cdd1c7e303224dc86910ca0c5c33e914910a61c0417090f885470a8c3cf87a109353ca6311862b0206193a77acac11d134a7c559449b8eee126c502898d151628fc5578b910daa145474a8cdd181a3c2471fc1c5108e180c9c64cc7901e22a259cc67508060bfc8a442a38546182405c86a716ae2c3c33886230c5605ec2a98643023e3c7c59c876304c2096440b856513412ce63cf87a10e921bd440e877701b22ce450289cd131a2a2c51f92c1144e3a5428a804b1f7214bc2c18f21126224cc49084eb078a04cc0e388a9098a3186407876c96731cfc4018c331a3a1ef4136845d056e0ebc1c683fe85471e7c3bb82a3167130f6218846b0796426457583ff17ae0e5c80d817d04c20964084813905b230ee19083ae9673126c55786d5228d126e401849a92332c2428789ee8e3f08e41b3826f04591c3603f8e3e8beb1b544d1449b98724a92193d02b08010a8e151879f0f4202e424d8c230bd6458c193938f0ce9142648c8d1c8a0f3cdc040449b85461e7c3d080b90eee2c3c3b186710cea05d424d826104b202042b29370893726fc1b083ff08ba4acc1fecda1255e219c8888d1d140a27344c68f2515850d8617f845a868f05f457542a38d521ab404087a101720a8c8b183278ec611ac13090ea854702e43d086a90d5a0a8c04042df85fe100a151c67d0ec609844df82ff07fe117491f845d1a3a0d2a0a3d17d0601043600d817b0cf502e61fe80b908aa0a8c2cc85070e1a051c33d86b7003e19f426b810d02fe028c16f92fd223d0b7e1fe80b908aa0a8c2cc85070e1a051c33d801f0d6e04340bf80a10d562c1c33e82df15ee0be49cd42df8a121e94283802109ae1ddc90f82df18c2004479f917f046e1d5c974410d87fa02e422a82a30b32141c38681470cf62c1c93f8e89021a10fc984817b064e1ea440a85c700360d1c77a432787fa02e422a82a30b32141c38681470cf605ec583843f24fe3a2408688591052126c1ff4147854616641fe80b90a0e1c3461d86ad08aa19ec00f85090a7e49fc33e84d7028e05fc05181cd0e660c9c65892fc864f480443b8326828f0a8c2cc83fd01721c3461d86ad010211549849201054616641fe80b908aa1c3461d86ad01024c24284867d021a135c3bb87a5028e458c1ab887709660f2c8b7924325d1051e1fe82a30b3202e428487a508aa141c3868c3b0d5a0204984801f0cfa043426b8777028e42341ff82f7245d051e0a3916e83fb29fc2108a58828f4b349218c0914a502e60fe80b9003e0a8c1b086b709a21c3433d817f0142028c3558b0709e200843ac83fd0b3217d438f92fd028d1c7e1fe82a306c21aac0fe80b909e219242cc875900421344583801f0d6e1c3433d817f014602842fa81cd1bee04343d08d6f04fe0ebc38f810b25591c7e79f922e8beb359c5a787ad25fa0d4c663453d87a212e229acb3901011246429916e86c307f405c84d10e1a19ec00f82a3034a05fc05080a30b3202041fe84f100421d6433e84d70a6a1eb497e82df22de12445bb92cd06a60d8229ac1fd01721344386867b003e0a8c0d2817f039a0ff42cc808100421d6433e810d09ae14d47948ae115ee20b417c84b7064d14ee97c8a6c8a6b19ec0d2817f039a02842cc86cb010219f426b82df064e21dc1ab84b9060245f41e98c5726550c9e8b7849116ee4b3216dca950baa2a0a0fec2db0eb20ff438682a30b3219f4086853b160e1adc355843f10b221fc0fe85f50a6a14f491c8815251e13c426b8c3d064d17d696985010bea4c2426788150cf6171c0bd801a8a770a8c2cc810d0a7602040ba806e8a770b6c38682a3021a1c7c29a853d2472205429d928fa732171a29dc10d0546))) (q (q (ReplayFast.packedGroup 6 0x1d8c11b8253053e0e1c68a83af01b20464087862b189e287a8ebc45d05021b344318c3d255a321c56e867d07621d8c338867504a609742b491d71a294ab64f289ad255a292a971c2810eee297c53587f913d226c44338865039214545f386e50ee61d0c189888aa55b1b9484f51d782e602025bac8671d1638ec256c41724c503561518509102a12b48eb8b7507621e8c188886708ba117c90392271f6e4ae41b28417190e1b3433e80b90ce219d40ad83f3056e1d8c129829f054e00bc19681d501aa3a3c2b58d1496eb1e8c05c920715ba489a284c0b916ea14243b1826105460964897856901023c642b8879f255a098412c912f0ad202042b892e310ce21a43f986cd0f86104c997809d269b19d407c81b101ae0e941cb52e3a25e15a40408571247e117422f92ff02e603e406b92e3074a4bc49c352e3a25e15a4040923f0ae24bfc07c8173269a17bc06b83a5023a0e5c22292e2a5ff026c97f534d8ad202042b89243224a4bfc0b980f901ae19d408793158d9a337297fc9a7013a0f2c74752ad94be250c530817301f2145497f80d69e33041478c4b75854614243d08b75255a2b228f0cbd3126e4782956ca5914da0d9420b8a4300b2498a56ecadd164d498e9bd83ec96eb0a8c284879f0f4202e43bb92630ca22dd44d489e1148a28d45178417190e0d9474a909f0fe61f0c15b92b707e6218c78d818f19ba2e4c0df509f8a2a219c5f3877308ca119c84f4b7596ea4ab297fc10f230d4b5e1198ce8a56f105c1b283eca55b219c22e846708be01644f2896d1496292428a8be71d2a33f43b98741021e09b44f783af02224a0e1e98a16a4c725c44d889e914de297c5188a4716ea0eec74a851517ce33f443388650ee621243a081c704e227bc04980bd12360e0c2108468a4730eec1e28a169dfb09c477e4b758fe62dd28f0c52d0a5e160c2ed50098dce21ba284c79f0eee14249014cf18d4e4e0a284c50905461e7c3bb92d70f3e1e843bb8cf11c7f28fc9088a3499e31ddc3cf87a1103a4b643a48651201228144e6898d1516145474a8e3f0daa1b9c8f088530b1a33c4407886317a624dc4a0894d1e421fac29580671e3a1a84424836d09b24e32678ca8b118e33c41e58a7aa3c32a2c4c689cd140a102420c8411083633241e58395046e0984678880f01262b9447b8887068615e44af9185144d33c6433922919fa11746785009900624d46198d1d10ca16ac2338c6f0c5e145c4bc89f1165e0db44f745098eee0a8c3d0879f0a12284453791e115851426941900913ca291c52a91110a11402632892d91da6321c37a858d2012278451f91e1900614264638508a013105c1b280591c420eec68e886710d22e5c59a8f35140a27348045165a2c646ea89bc67310f61cac32391e0a1d7452433a4fcd95222a0c3498a869c874b7458742df8a2a2a42151c0b905460b7c3b18f3d12322ba461e8e43160e217c22080810ad242a498a4e4385fe44dc91c885e95d31e844148e42923341ec42b437f88ee459216fc2a301721d8c16f83111232094c12e82a9160e215c90b885f088202041bf8ae908ba0fe433a86cd10d92ba668a8c5f161d0dfe6c185650e2e0dfa48cc2a301721d8c79e82df062220543d689bf15d2095c1178b0710ae485c42f887508820d8c04085e70b36158486a891895d31d8c79e89bf0622098c17f885f10b242d4355887f15d230e44d14ae9937e098c17f90b515d24194237846d00350b7e3d080b905461d8c79e89bf22ae0b7c12b822f160e215c42f8833105220d422080810b36158448c83f90cea077c378494790d234742a04919880e0cb40bd801885bf1e8415180b90ec63cf46b389bf22ae1e7c3bb826305fe217c33e86b1216a251c48c8fcd0cd6361400d847505bd3cf65df8261160d251e05c82a30ec6455c6b3879f0f421ddc13182ff10be216433e86b1106620a479e891992b22554496891d128e269c4d18953135624d46198d1d08c6396448c4f3d84c60bfc4df8f3d20ca43ac90cc66d080943ae23a810ca0cb098c17f90ea9e7b15ac2e3850b07fe117443489350a8135e6846840093b72e8c0ef92b28547276c15180b91af21d8c12f826104b233a479e86cd20ca4bf42b4866f211a31dc2004f3d987a4ab490c917b262a027c04d809d248645242b491f90d9535e64ed82a31e7a4a0483292fd0ae219a42b492631af1486661e92ad262a266c2b4856f05aa4adc11a4f3d93b60a8c05c8763187a4ab490c899b262a2b1c16a82570ad21fe48bd808110ce117479e521981720a8c4ed8763187a4ab498a92190ad215bc16a92b784ae1f0c8bd808110322e8c79e52ad82fa3a14587867b226e2e8c2b4856f01024ab400b5219817230f44a9809f013a4c5401188190ad21fe43e18867059a26fc22e917b0102490c154867d036206ac604901b134d30f62b884d50f82170c97e49db85464d344ed80b90ec60a8c18890d518793c668a4862a987b097c3d682591d0a2ba41308c3d0cea19c40ba817b0102159404e82d907fe0e2c7474c3da292490c7db922d245630f43e58a9914f631b455749db85460c449a690d513b5360e33a867102ea159404049db93b62b0415192b693b7276c3d182a301721ddc97f92c704a6360c20383ff02fa05d4204836101024d9478c92189b073a146c186750cf6164c0374f198aca) (ReplayFast.packedGroup 6 0x3c7a863cc331a3a0c4c4018865126a16ac01e8da1243e19448638b43249a27945178a49149a174c7ac845f0fa623ac47e8e6d109a23e647c800b0ab21ef4927c7d50619493618981c90b5600f43ea924d13c228dc45480930fa6227447380eb006209d2926c7d5062616ac7cc805904864932902c30d0f79431e90f90c687fb03543bb83fd08f648144ec8a11157a2b0c522929d14b621948f98271250a24d2902c3fd08f6035490f87ab0a461ddc927860925ae28144c68ab714aa28fc12183bb0fce1f9405c920513ae256c53492e30fe64bcc96e8aaf1a6a01b476a934d9252139a96ec8770bda1904353934b2046492482b8625041608341a892dd020d4bce36686d5155e21dc3539056a5c721943b688670ba612fc49084e6a5b324dc85152d7a43e1f444018a01139228f45298865126a47c4942cd1d0b56072402c8b64a49f487c9278a05139a263455b8a55147e2a641dd82430fce1f9490284df20e20d9c1b48d3f15e538464068e10a49f487c3e890c7900626245008a3d14a62a5c83885f710ca0da45c686e7186624d428b89ee87fb035490f87770ca20ff48638a11157a2b0c98b8a8119ee4a7461989351b720f8423087d50b5649362e987570fa623ac47e84bf061a156458950c78eee03541fe8da1218e28144e6898d156e29ec52a8a3f069632f423187e70fca108412183890332221c74a8ae4a18f431c3bb80d50f56200c49a88650a161b34926814596ae17b432086a71b7607340cf80b9041e15240a28624a18f03543bb8da1249e0ff490f90c6a49f487c55b8a7b14aa28fc54c834b240a108412191cf8c1e0e22863c803186624d4432831303923414317884d044a1f445008a5306d227ca5facc33157d2ba61e083c314291bee4018a68854703f431540d581aa02e457482a30df61d8c5fa8ac514da1fe4863825304ba44bc583856924b23e72863ca6d236a263c8638ed2a36b3e745364bf58172035437d8763046e2ba4151877717ea0a043d1825f04a609748978b070ad2217c92c8081034644bc2b791cf0fe63a2c7b887c305ae028460c939297eb02e406a86fb0ec62ba415187770f5a2fd423d898f218e26fc3e3856924b219f458386b105c24dd49728ed312e2291c53292510c26302c36a8ddd01d61a7a863c44725ad2fd611b884f0ca24a1420482ff160e215c43f86f51eea2fd46d089bf04c64dd497287c30f8e08643f9856f103246d4181802d1c5e431c5238a5d07123af44c580e313e61db25fac2ff04b23cfc2b4912e8df72ba406a86fb249e2fd443a921b1f6d493e37d82a314da2ba41888f9c8df7035405c86fb25b232b492752d98796111c1ca92d784c22c1c42f524f85462ba4946931326461eb437d831101aa02e49428f3f0d6a215c43f85e70b36154c92752c794c24ab64638a72a49f1ddc39f87bd126a30cc173830f044618bc42683e913d2493c15f46fb8df62ba406a92ad05464a347db845d0d9a02e4963885f08964b5c14f8762a5af00bc6fb8674a58f4b3458352ada55a1bea168c2d1148d4ab61518ae9251a4c4c39f87a3270e0c443bb8be6996b38bc50446fb95d20a8c06a87770f5a148c37d8bf510ea4d8c9ba8ed30feb42cc53246fb86223684942936326ea21942048e2f251a431c0e487f5062626c45188a5d0e7e1db419e8edf0b56123c2c388a90df632d2942c85f23bf2164355887e95d3035405c82a315d2477c3b1925784c20964583912f10be15a479f51df81aa0a8c7d58d670f3e1ddc96c92a31006231c84fd3231ecb1b5453b4ae981aa3eac15187a101722ba47698a69253e2992574c76315d2215c61ac85905fe2c1a284c69d0d36227206ac0d5186a02e42848ac9054629b456287f91eca28344ea899510ce3a5478d87e30fc21d8c443825304ba061c816912e9f3b231c53f4c359eca035428482a314da089c52c8ac50ff202e443388c710ca117453f86cd24360f2c61e87631f3a098412c83af248630d44d04f6581aa14249424d15822227ca56bc64515ad035606a8d1504be4b1a68acf6501aa0a8c2848d150f593e9e08c80429a2b3e9c05c909f0fe630f43b187c30f82098412c84130ad2020468a809d1f0e03e49794d158fe61b3443192710ff230f43b187c104c209642b492431a2a008a84fc0b910ce231c432845d0d9a30f43b1826104b244bc2b4856f01024bfc0b9934c9f4f1ddc188928d1f6e1194233909f133228445228fa71585475e31791df13e5427e7db846708ca0c443bb909f1c5e1f8c23384650fc21f2c4e6898d0daa3a5455788a91bb63dd4845869d1531427e1888777141226445208abf1f4f3d6449a862f13e60db45974f65854629bc06a850914d61fe405c88650d9a495c61c8a65187a1d8c1308259225e490c4a185691a2b4ce40404b758e821db206ac2a30a12035468a87a3258a3d947698f7525ca089c4d6896d13ca4b149ba8b750bee11942338b8d0fc622a47d3908a9ecb1e8c9ba80b90ff2219443381c91ec93e7667492d704fa3e727b2d3751462291c1dd89e9136225c474a87e30ec608dc4df8d3f0f861f1c2b7881906063d9268ac2a30a1203543d692e305021ddc5ba8d1513b228445488ac70ff23a5484f4b7590ce2dd41b28e8a9a2b02e4151850901aa1eb4971877708ba475c4328f871d160f441b28417190e2b7433e83bd187a)) (q (ReplayFast.packedGroup 6 0x3f8e2f68af907820f144f68fe313b92be63bb8e7b046e2be492a89ec95f302bc0568af909194e4e3f28777197a1f9c9b8c73725d22d0c9b4d14d26d14be62f688771e6e4bce040820b25f14b5e1668080a39f15a4354859a95f302bc056845d08be123c4f4840907fe33d420082cd02fa490c861892c89231f9465e87e7168617b439b86cd0a46124457c83c1078a29cc50f8bfd22192be643387f3172e27d497485ed0dce2b944438187219629cc43b8f3724862be2865c4252142214a248c9f50e6e4ba45a18863039205a47ac876d0b56174c04989210a2e27cc317891b09ce2134777836d050a11a44fa87e716863a4427384251dde1244141938092b71ddc39b92e916861ebc40e91192196296c54f8db907764b5c4ad8757101a162c26f86e725e5432e3bb873725d2473c86552e9807e00f43b851cf8fce45345cb87e5197a2d0c8cd514d8e6e1f9465e8b4310c605a43b6803d26e144664f283bb1f31432e3bb8cbd168617b439b86cd0a4629344de929913ea0eec4eb87e50eae298497187f310c63c9453988771e6e42ee921917a819f03541fe87ab147a033c747cfab2425059e583917a819f2af40678a97139228044c48167108e3a3c85d8aad241e1b6436d88530c22184c57282f30b16446285dce8f0e861d0442386e71d2a42ea747c303101e219c22e846508c2299c53c8aeb079605ec91f8e8ea17717b437a8a97139228044c486cd0a4622b4451854112462224469806700d613a430a80dd144a07d4323910d14f20f0485d4167a4261b342f6816707820f1453c8a251fc7191c88641678eee148c4c48a0113922a5c0b38867101e2e5c2f686cd0a820b8492188f914f221dc97c931f04162be60408acb8ad2166a47cc3371595150654b89c9140226248cd869b0b164ba20b3c86303923d643b7876d04e2174c4908e6d13e6145c42680c118822be430a40cf957a2a5c4e48a0113121ddc5298541108e1d043a1905b019e483c58488530c222224213914c819f1ddc82d87430e82212442383bb139228044c486cd0a4619447f1886300b2072474a88f904e20c2477e8773052608fc31a80cf112a2274027869b1825033e462888302ce033a82dc42921953f8e1dd89c9140226247928867095a29e43f98a6710ee1f0c16692f9041647da47cc7430e82212402c81c9012622b448d88891fc611a22a0ca970776272450089890f5e19442a08867172e203c37385f720e222b45e9836706d224bc47c888900d6109c11f896f239e214a47cc6e7233601a434d8da68a83218c3b7876d04e2145c82d43fd81aa1eac40e83fd11f22adc2a09393273e1ac46028a7b1c2a2efc534539f958621944078bc3131a273450285230fce02e48158aaf195e1f949cdc06d110e24dc57285d920c61c12815c64120554e6644385d90d3207bc3815393956e487c9c98d6714f638545348869087a117484a8b8702ea05f49178ceb85ee33aa9c9ca99158628144e6898d178621a4432880f0fce1f946a8938f989e41c42fb81c5018e18dc9bfc09313e6246c1b58468a6f71a4c6578f13229e214a6a8d0cd20f9150647c80d5156e0ff490f87ab1aa23eac2a0518d87821b6c36c886308c23d648c688ad04820bb417988990532270c0274d5195861b343bb937b1aa215029bdccbd0fce26344e68a0515321f949b4898d139a2814431876d26e316ac8cd5369972e466e3738ae52156221a8c6c6db01c142ae34e8ff110a523e61fe80d50eee200c85588f910ca466c6b38a331006231c5189157202b1b5451d4911900647cc49a8d1d0b5611840e4809311ce09d43178225109923e6401921f12220f0480a8d6710ca27b41b888f8a02b33dc9b48371243e23e63288b43186623e449a491190060dc432891f310ca2d0c49a918d109e359c47c805d00b602b402f80ab015e27b473d848f118e08dc204842f13d241141ca891101b20f3c09b901491f334742d5826f04e2200c2e99371118e18bc47c884ca31b347449a8b43100647cc137827110ca0dc48c6847b26d24dc60e485ab04e200f4049891b08d218bc9b8884ca31b19449b485ab0ba618bc426918d11f31f4c47c537186da0fa44f784c716254da63e88a10a31b0f848c648f991fa23ac47c50ab90060ff406a921f0eee19445008a3d2156359c7e5893523e234742d5845d0ba647ec47e9095056e1ef472084c70ab142ae06a8a3d10060ff43d587772156219436692131aa319043538d510c4542ae29190aaa6a321dc863c20d17d942ae54b89c914022624401921f10ca24d48f88f591a3a174c0e489211cda21344f98a97157a002c0608c4126d22be634d84e887fb035490f881d0eee0ff442790c7140a27344c68ab714aa28fc12183bb01721d5c855858b1532137c96e8a7b10e62be41708e21160e21745344af987761fb44a2894b114a03ac6498af907094b7612183bb0eae137c2c5895b25ae2034979846325b94bce1dd88a9128a1fb4033914b06d2258296ec2ef0fda25144a588a9114a418c20f8488a5af090c1dd875709be256c82dcf590eda1dbc43288670b5607242e989ef1cda416a855c6b10c56217c06c90aaa50b07340cf820ea18f0ff46b390c6a49b24d42d58c330faa1f4c68e81c906263a440498e4d123611a2863c80307fa03543d5877710ca1b3486386b10cea02e4311862b0c8a) (q (ReplayFast.packedGroup 6 0x90c528496181aa1eac1fe80cf0d9a051443387f30bea25848618b0f22f6393c4a98f251335258688991488beb1b34846824121862c3c8bd8e4f0be9090690c9148828b19043538b5720ae36ec7d290c3105221dc0cf81cd01720514107932d0c4a03dc02340cf819e03541fe87ab12c202e496e824116a1120e33e86110dfe160c857848296a321a46b38b50a77b3b4c5334b5188ba378c8fd424181724b74291881d1f5609045a88a369dbb005c76e4b51947627844d4896910ca2f0c40791fd0cfa1a4434a8af927363b4c1708a3116a20202120cfab01721ddc12053b987820e041d98eef083e162c7065219859a48643e250af901a167c3b644838cfa2c1c30987010dfe0b848574241a5ba09049de8e1514c221a422e8de284834b74291848325361cdc432880f25d20902241c73710ca203c5a192e92536120a96ec5690bd21ad42cd424197862d0c40e93b923fa19f4348869515f24e6c12082f31dde183c96e93b590e646e296ecda1071229228fec7010dfe418c45489310b0e1762241c86908ba2f0c39b884f0f5e148c40e8e1508c64b749da848323fa15a49c7c5e90b3547f657c8a471bc74f0c8bc91fc95f33cfc42f4483915222541e0867d160e1c0462982e10906013c070823b0531258606780d507fa1eac291881d12c2262450089c9152e2af457c8aad241e32bc429886517861bfc179880f0b0e4e6a57cca3d103a1bd42f693b115f22724500898910ca2f0c434880f0bee378c9c74af9939228043d783c11c2a2194533880d101e4334434845d08c62b944548901119a4f0c204908d10a6294c34d87eb047e438c1c480e903e92586067896115f229126e3c7e727352be651b87370eee2be44f089a912d2371a57cca3713c226a44b485f7171a1f9c65e849110d125860678af925362be406780d50f56148c40e877712c226f454f897d152a1f9465787e727422f0c9cd53c99786376c43453c79ec6376a9e2c9310bb1346e8b18d1a9fc7034c1cd49618eee033c4b08fe2a78329949d6cddb207b1a747b04fe38e6e2d0c9748dc790ca203c40693c492c32be439b80cf01aa0ff43d58523103a1ddc5a192e927424a6c4b08a9f152a1f9c3f28bc310d2118c57288a912624e624b0c47b10fa207443289610fe601fc2b485e917fb48cc42083190f892be639b80cf01aa0ff43d585ed27622be41d883c107760f145fe8fe30dd61ba46e393ad13d93f8e2f693b1207a3f8c4f24bfd94e6293450f8bfd10ee45f4106902309760d5c9214dc79b8e4eb643b85ed10ca21a43f9845d0a0e1ab410590230972191c1a88fd89b8f26d405b85f7171a0c0c627884d10d207146e3503d8bda4ec439b877725d24e84432903d0fe64be4539503d978621a462785f7038a21346e3c8ad018e371a57cc3fd01aa1eac2f693b10e6e033c3bb8b4325d22be481e93ad10ca2f0c43493c70fe62a7c53987e50fce21dc28381871bb629840ba9164a77f45f49e08aeaa07b02ac05789f5052e17dc81e8864a75b38549d0873725d22d0c40e8961153e29843f287e71d2a219443487f308ba118c5728887030e02041668f170cde1f124b0c47b0e6e4ba45a187af10d24eb43f3896095f303541fe87ab0bda4ec40678af9277e4f245398c6725f14f263bb93c7a7421cdc9748b4317864f169c78868a78710049e0c3ff02ea4b5a57cc5ed27621ddc57c9118a77f1ddc70a93a10e6e4ba45a185ed27624efc54f8a610fca1f9c4328bc310d21fcc22e846315ca221c0c380811c9e3c5c166817d15ee26aa9dfc47b0eee1cdc9748b430bda4ec43d7881d277e1f9c4b082eea77f1ddc2f693b1103a4eb623d93a10e6e4ba45a187af178621a42488961a73e4b7452d44918fca3542067c0d507fa1eac06784911f5640547d589610782359c7b249619f5625849d653bd9ace29ca9ddc2e10fd94e4e22e845f14c245e40b3518d83e23b12592c6db27421cdc97486d915ca24043f649619f56258405880ad015e27f46b3870713da19f459249618eee4e8439b92e916863eac291881d2726019c035824105da3bbc14c84df231a4ee436c86db12c222a42fe8895009e037430986f9109a031c098518d8e6e4ba45a1884f0f5e4b74177918d276b4ed452853939f56207436a93932773359c53b53938eee1b5439b92e91686213c3d792dd14a24e4c27293b78b1a31329c9c6d5276a2e5c9c953b588ba117c5328bbf276745e458353938eee4e8439b92e916864e4a73cce7910ce0c241898292a76302e48e74491819e12445228a370eee32f43f289e1135225a49d7c7e726d14dc665e87e5219a1f9c8a688a5110e2e5c47b8ae5068206f424644918922033c06a93710f554eb636a8a94a74f24c40c985d90e0d4dc640e922d274e1f9c3f2877727421cdc9748b430a464dc454a93ab8db21b6c57288a9110e24c434c85d910a64ea60c98706a6e31f9c3f2877727424dc29d3c0b1015a27d44fe86930e0d4e9636c86db15ca221c8b7c69912b71094429449181aa1eac2f680cf0d9a0ff43bb80b912b6473c7f1849127424e94540939f078245ba9d2c87722fa4be4416881110262d649d1c20518614e86138880f02d14e7e22e9317211a0ffc67a8401059a099440b839aa2df1cdc9748b4305de1b9454f916f27271b9c7f988e4a2df2a7c272858d22dd12463bb93930921) (ReplayFast.packedGroup 6 0x2aec50689d5132a1eac291881d153a099c57a8ab30d261f943f38d35178621940368887101e24dc57285d920c61c0a57ac24101aa1eac067826715ea29645218c3f90d230fc02c8a6c987f17b49d89163215e21a257ac0d5019e290c55d8a59159229fc73e87e7153a2b2450689d5132a1f945e185f493b70da457a426784ce486a4b0ccbb19ea15a48b142678d9a29645648a43157617b49d8896110ee4be497988111026099c9598a6d040a105c59c8bed0cfa4b9a133c9db04cd258654e8a59159228344ea899514fe39f437287e50fce17d679283fd88c23542120c0cf01aa02e43d58241202a2b5c81583fd14da17d44b04b1f80da221c49b8b1e97fb203428c876c963f2b942ec8c3e92c3385453f917d10d211741e58d9320360e5c10881cf24d2028459245f5a056486a1fed015274e11744349015274e40ac2fa8811102611dc9594241819e2b2406a8abb0f5609041fe896114da2c7c3f38bc315661f9450689d5132a4f1c4344b1f819e035455d87ab04820ff490d496188622c7c9d38aeb07fe15a44b0817b05a648fc00d4b1fa47e276e236846f25650ff62f6887707fa1bac37492b310264c321fec5ed276245f443b92f325f20d5c408881327464aca120ca7f07fa09044e9ce1514d909061208c77274e01fc2b485e918ce21f45fe49c388ee11d495942418bda4ec49d382410dd2276a1fec3fd0bd24ec490d4961997605f44d043fd95922a7490d86cd0fce28344ca824114da0ff434e869b110e117c50689d5172e219c40790d887fb2ddc5364241a11a090458790c30ce226842b782d5251e10140bd8eda8483490c1668af7216a10144d0866d1975033e4e980d50f560ff4067901504821ac47d58af922be4ef2120c0d513a628f44e48a01019e18241fe87af0f56207455e91d7155a2c7c5298ed30776299c69a824110ca4e7c5e18869101e29e42318ae50842302445b89010d2e1fac11f833707660e244e190f2848303544e98b1f07fa033c8eb8ed314ce1eac80a86cd12c209043f9886708ba099c6e3d14922f5258606a89d3147a2c7c52983bb07fa033c8eb8ed314ce2ab455e89c9140226243d5901514f2258460484610df21a5c87193a4963f274c06a83fd019e475c5568abd0172272450089890f5640546e39213195e2f0c434845d274e299c789867d0d2e18ac9e38b1f24d20b841324dc781aa274c1fe80cf23ae02e43d58ad7147a28941e28aad157a27245008989202a29e47028a67274e11744b0886893a703543d583fd019e40544e986b1180a215c05c885f15f2188c31588710c8a3c7c1ef8fc70cea3ea400e80d10de235ec88d8b2584fe0eba4e9c77701aa20743d583fd019e405459280b923ae371c4e98a45147644647698a312777458c23593c2a73f21a422e93bea23327844d489690a4632bc3f28cbd17864e6c1708f190101274e3bb80d5103a1eac1fe80cf202a2c9405c91d713a63b4c40e90151b8e148c88c886908ba4eec9df926727421cdc9748b43273d4efe80a93b8a77729949dcd1632785274e3bb80b91b8e148c8be87370f5e1ddc5a192e927422f0c434845d277e274c5088ab514de3c6c1e589012036364c0f180811e9a4eea4e9c86917861f943f389d325364e7e3f387e5178632bc9cd49d388ba4efc4fe8a651bb6061c1e58b1f0102274c17b825515ee268a6e3c5231b8e25a44d489e1148a28ec51993ab142a2b5c6d08865145e20344078f250fca118c3f393999a6a23926e3c7370c12148c9cf8ed31b422194406880f16864464974939914ee29245408d350fca371a9ccc86908ba1ebc2318ae5115222dc480893127322ad45378a5b1b723bbc9dc858b06d24f0c3f6840900ce0cdc19893cb938603ba9ccc7e50fce221c9cc842514a2214c121819907114e7e2918ad70e6e2d0c9748bc310d211749cf93a70fca1f9c9e58a7713da4f1c52e53cb9c2a29944f48a192757314c43286990d2e20344078dc69a3319f48a48853059a34629d3d08d2785475e05c80d520561eaa592c0d50f560ff40678b25202b15a42f484f90d5e166a592c0d50f560ff406786cd028a2c9480a4e1185c202025a8c7e50fce32f49d24b2581721cdc06a87ab07fa033c3668145103a1ddc5a192e927422c9423d8b511c22218c7ac876d23ae1b544fe51d78b560724049891b23ae11a2708c73725d22d0c43393a71da6499c88c8a4714ca1f9c69a86db1c214e9e43387f327421cdc9748b430d9a486433e914905c248b49d380b1015a1c1c4fe53a7972e148c3f2885327561b6c57288a9274e221a9d5ca650836221c86c4b51a2c609043f990af10cd09068b186cd0bea09048bd8357059a393c94a4241a2c60902592c77727421cdc9748b4301aa1eac1fe80cf0d9a0514291881d164a2a0453b89ed0fce1f949d54b25817203543d583fd019e1b340a2881d0eee2d4459292e390c6434a592c3c10e6e4ba45a1886705de1fcc9328b251da6499c7928a46964b1b343d78ad7243219f45925265815a02bc24652198cea430c151862b268a4992592d3a10e6e4ba45a19219156a28b48c68b24a4331f945bb93a514c92d461e083fd01aa1ddc5a880ad015e4464246908d215f11749e14b5187821ddc9d0873725d22d0c06a87ab07fa033c36681450c12148c4b0845d10c64f0c846922d0fce1f9497193a51dde))))) (q (q (q (ReplayFast.packedGroup 6 0x35436680e102f21c3405c80cf0f4a30fc33a8f2908a6034c31544538cea430c1aa807b00fe02e40bf90ed268a075c0e6824f1052114c25c83dd1f8e18aa61fc0d50d9a03840bc870d05c2033c3bb867d187e3e9642987e51f4a1b6436d8d5b190e106c4f2896d135a4df26adc9711ab53e965328c8714a1356e52389b113d2406a61fc25b0cfa269e62b92608e1b01fc3538b572186419c943913482f3038436689a701aa033c3d2870d21860d5403d807f1f4a43b433a86711bee05e42b791551ab617bc2da92aa828f1c3486180cf06aa01fc06a87a504b630fc33a867102f215bc8aa8d5b0bde0b1c0a392aa987f30fc84d8fa58596446261fc25b18ae093c04e90d8934f038436680cf1fc6269c17087af0f4a0a0440e8777133227645488a9f14de1cdc6228c3f215e296c2c68365047a1fb44268e1b128930fe53790c321e62a047ff88c71dc2266a4d3cfe301c2033c4d3807b0d9a30fc33a8fa502f24c048aa82c70f8530fe36690c306aa01ec40e8777187e21dc8768e4f247e20ac4098731040a0062876c09b21d930fe1408453187e093e12782cb0601269e36689a721e7096c1aa807b00fe0f5c43b917d23ae48cc455839d1ab604224d3c25b0d9a430c1aa881d0eee3ffc4d382cb22093ffe12d867501a6414a4d3c2810082269c4d58037125a24740228fff26e13f8e17080e10f5e033c3d28281103a1ddc33e8fe321e642be4cc89d915222a7c52d873709c63114308823d0bfa17ec4448e1b1292225430c87ed01d242ba88bc04d0a6143ce33e83550d9a35944298877081243cc2b89117247e4a9c25b8205003543ce33e8d6506aa4b7410287212512492487988111026006296ec3550cfa359443b885308120f4425d5289840a1c848aa9248a4670f7410684baa1e7250c64389529fc71ddc06787a501c20b848fc825b06aa315c7f18301058e48fc879801aa3f32a4454f91eb89c631327f1c25b06aa0b843668c5706020b2c16390d91fc619ec2b7801721e743cc8ebc877040a2d72879d0f3260a2982879d0f30e6e4ba465e8b430fca138c7b99368a1e7297c5bb8a70a1b3250c04d809f008201145bb82ad07ae02da070c0d501c2033c36680b921b2294c8799212a39f15a465d50f3957a3b6c85d87bf059a473c33e8b0f0cea3e944a7817b21e5473e604885314f210249c290b5049e253a86cc6cd04ce484a083c1af0101038606a80cf0f4a1ddc07081070d9a371c16691190d9a371c0a28355059a01fc17087bf21b205f474290b50cf610cc2b7887d0bde210423b9154a1b3268c4a98037123a24b44cd86d90db61f9480dcd3526f9041e30486cd0f7e1e943bb86510dea1a9c5ab8fa5161e45ec0ba817b05c20514879891d12a62554496899b020e0aac4d341078d4e05141aa82cd01723b6c43b8433270a0aa425d820d020e44d2155c737076e30243f28ee32196218c5f340e18eee033c3d286cd2036436415580e122f5426e4d5869313452f2622e840681c31cdc9748b430d9a1efc5e482d505a6426c36585690cf605f44a989ab13462554496899b0db21b6c6228cbd0fce08f4070509b835e05d433d856f2136266c04d91f8a1373a1484d801697932f248eb86ca979305d40d8840485571ddc06787a50d9a406c86c87bf055645ea3dfc571247e4a3c08642ab8eee033c3d2901b0d9a43643df882d054e0aac5e4911580fa47da5e4c081211a06bc1ce47bf8e6e1ddc06787a50d9a406c86c87bf07ae2c54218911505aa473c2b48bc912aa010402292891889473e21891290101445688a83ff0ad2117462887c48f7f1ddc06787a520361b3486c91eb05a60b5480d887d0eee033c3d2873725d22d0c36690d90f7e15a42cb867b108220448e747bf81021efc0ba867a8f7f03542b787bf0bde4aaa8f5d11523af15a43e351cf82fa05ec7538b59125a2d444d35115a22a020286cc70d06aa05148618b0f059a01fc39b90d9239e4416727934f0fe644128e7c9a312a6266c4d59033134d406e05c86cd019e1e943bb826721761cdc76d86cd05022074166835515ee436480d8b0f187e44661279214a1e74a3c00c501b859a2bdc33e901aa1b3458c80a8b14a037406c1708281133227645088a91153e2a0452d8c4509c640541db823d0c2210244258e1b1c96280c44a889d215f01342c38530a037406c5398c091499406e62b9015860242d411b824f188a2552133c0b904ce3b6e2f591ce84cf099c15382ab211d051621c8355028930fe4a98037123a24b44cd89a713560edc9b84267a11a42ec0a2c2cd04b60c02067c0cf028a099c56088030482219257acd6714fd274e90d8864938f2c1c1ab91ea84cf05146b380cf028a090453f89d301aa1eac067814501724b741338de303be11d491f92b284cf033c0a280d50f5602e496e8af51bc509067d5921a828b033c06a8abb1592363406780d514861eac1208a5904ce05144e38edb14da30fc7694edb938e03543d582671c0b40549dd49c781aa1eac067824114862aec52c8267017229fc4e38a6d0e0635846bd8e050de2077c0bd8d451e2e452422d81ad0c55381643e856f1022178c74d87c505ea48ca6b0caf51d0a32e44088813256605ec78b90ea9973362c65c89a095eb11dc23a92b30ade20446b087c48e0702e481541458d9a051490d4267819e090452c8ac901aa) (ReplayFast.packedGroup 6 0x38406787a514be33246818e1510d229c422e8dd586b20f5c43b917d0965340e2f593b099932a0c4f889b912f23f345438b770fca4dea663c3d7088621dc25949a1819e0514070886510d21fcc22e9115274d1c3658a8a9514e632bc3f3907c88a710c46ea42679f9a47f454340e181aa038455d8ac91b1a038436682670e1a114c8a490eb218619c42b4808102de05cc7e389a088a7035436684528e1b1b346b044538e1a486a133c0e11592035455d80cf0f4a2a3c3bb8a9d04ce114c52c87e714da105c271873710a61a6c3ab8a0d132a1ebc4ea86511991114e07080d5132a27545068abb1592099c5368cc715661b342298ee11a05331e3f287e7198d340e05c92431a05114e07082671592486c06786cd04b60d5403d8a6d08a6430c8798a7f1ffe26847278ead8fe6231a133c0e1153a2b2406787a5151e035455d8a0d13aa2654366877704ce296476d8ab31d5a42ea76dc7e50d261cdc3f38d8789c6361a756c7bf14b2033c1aa8ea5086629fc60487bf0cfa1a4c5878ab31342393c7e38829105605ec39881d11e2d099e06780e104cd331e36c86db1ec64f1c44e8cc710cd3a9616690b5049e2682681cedb01023f8c99c89a09993138c39b905b047a227470d892b109a0da4441850f099a169c2ae42678d9a099c90d44538cfa315c5bb845314fd07fe084839c81c3035406787a505021ddc32880e1243e07fc50089c9246a2a241558ab683ff038406a921f019e1e9414087770ca207fc4ec8a1115862a4494e82ab986624d468e83130b56174c28781c9115a23f459d8c210547088c13a41ff83fe038406a82a3019d0aa621c92768547487c05c87a50eee19441548ead05461f4430487a50eee28144e6898d151629543f38ea506b229ec5a882aa8547452478c80810fa218ac08187e705460cbc1ac8a7b262645dc664848685470a8c36687a50eee340c128913912b13ab63bb87a501720aa432882e106aa3ab43e88ea58eee28144e6898d151629a452a87e5197a3a946438365082e1f944c68a050c121ddc37a8fc505563b8c4198a7b1e6a063c1d883bd07de289c22e8fce9d5b0b8412d87d11a0728144e6898d14d21f9465e8d0326821b6436d8f6311c9340e5458cf100ae14545d4826d1a050aa636686510fa228144e6898d15161f9465e82a9229243ac58786711b0605d40bd89590102163c2b08019069e09dc7568a550fce3a947e2c98d140a182437a82ab14f649247d2c7f317cd3ab6128862b0206015c681c3cd05590aa63e882a905c228144e6898d151629543f28cbd1a063a969a086d90db64e62681ca55131a2734502835505c2182414086510dea0aac53d843310ee48cc51383bd0dca1b9c28a88ad11522ea459d889d0852414413a42a98872091e12d926083ff038406a80cf0f4a1ddc92080e101aa487c06787a50eee091c4cc89d914222b0c5488a9f186624d468e8c4509c61f4c3ea81fe848f340c3e887e5140a27344c68a8b197a3114178936883ff0c4c10d8e910ba639b47724147912e24cc026904c81c307fc07081471dc21b3406a921301723b6c92180811fc64ce44a741ff828e02e407087af0d9a033c3d28281103a1ddc12381ff133227645488a9f14de1cdc62282f105520dc45aec365047a42bc4268e1b0b1a25143f642a9953e2a4439b8c4505e2138c5378a1113b226643d7881d0ca20aa455a86d90db612b46d98ee51c1912b642585fd1f8a086c10e816910c6203c1fa83ed1146063475242a9953e2a4439b8c4505e228444cc87af103a3b6c8fc80810b1a061c7064247a29243ac3388569102e18aa0ffc0e1028e3b8436680cf0f4a0a043bb81ff05522d7433e933b205a426c7e381b5048e1b647b186930d2e26f44fa897d197a22a47564247952a27f412383650fce45342564b5d90a60bcc7d242a99dc202e43668edb2486020499c86cd1fc61ddc5ae41ff828e038436680cf03fe0aa480d902d8cea19c40b9902ca0371ddc3d283711dc20a0436a82469fc7448c7e3d23f02f305e400c4247950e261454a89fd138a268c39b87e509c6086459187e7048e3f1446f8c499dca2292154c0cf01c2051c77086cd0cfa312442984091f8e15a404081af05524a2a7e3c67b01a63bda154c2a9072d3b8601091ac9893038433e88530eee033c3d28371028e07fc624841b0fca0bcc2048ee10db21b6c7e38251251609449064fc7806e24b448e937c9dc32a1c4c28a9513fa27144d184e3113a086470d861098931f9452f8a6114ca25c44d889e909c62d4430c8197229d07fe05c86cd1db6490c04093390d9a490c86180b91db602043d2877716ba07fc414882b0e561cc4104864c83ff48fc12887a5265a07fc6dd864d01fe3aba5aec9ab006e2554496891d09c61cdc3f28cbd0dca1d5c178919a82f3204c9964147817203843d786cd01aa033c40e82e102f226245008abd14ce2d7455686d91ec6051c6248a53190e1a5c8084c4994ce2724500898900fe0b84624867d0d2e48649e38c509893096c4d3414781aa299c55e920f028e321c5294b5d94ce28044c482e10f5e20743868a9716ba294c643905b0d3640425aec70d14ce0d5403d825b16ba430c8798a791ffe231c770894e96bb19f462b92f508a70f5c43b8b5d24660e74944810882f3038436680d502f21c34229922c987f15c462484d488a7)) (q (ReplayFast.packedGroup 6 0x1fcc22e8cb902fa3a1478b8d7b2292390c05c81dd0152193c3114347819e03240708347093629b2386c45d075d126e43288691c2a1fcc22e89b114fd0d1e06780c901aa099c68180e1157602e41a38a590d4e2f0c50689d510ca21a43f9880f08ba188c3938a7f08c6228c49f86f51592182432887e518121a840c38d6112a60202064c26701c2035406787a5103a1ddc32880c9131228044e48a89157a2d745568caf10d22f0c6ff849b0e1a299c78d8ddb17260b9c05c8f29181a3374529884b037e4cfa386c0d501922af40708777019e1e94544881d04ce2d74556886908ba219440787f3139228044c4849b1bfe2f0c30482810ca202e43868a53198e303453c8e45109610841db8d3896bb2a244e48a0113121bd428a8cdd021e3dac4348bc3181a3c24407845d038a4784423884b0c06228c45687711112230c136821b1d9e049409583af070a0f3452940c981922d7413387af01c2033c3d28777187e35fc94d886908ba1ddc05c8f2918923f1498b4c4997861cdc9748b4310d21f946248cc90fce33740e28d5a9aff21a422e873716864ba46bf8fc58a2a33745d48f19821e09b40174c4994ca31245284d7f90d24c5c94d867d093635fa61fc0c901c221a422e88650fe62d7413380cf187e26c498b4c3f9a061bd4434845d10ca1fcc30487af050220743bb86510e6e2d0c9748e33017230fc4d887e51786219443483171a3231243f38fc714b934665238e15149130fe35386230c560414040921912a70d548db40c981921c3413380e1019e1ddc4a98737017230fc43288690fe611746c5899b02fa3a1478b84011af645247218cc703ba442422d495381921c345ae826701c2033c140877710ca21a43f9845d1a3202e466388650fe621a422e8d192536362c18b8609103a194439b8b4325d22f0c3f289530fce3912663c7a506b2331c311864f07ba458c25881490c5539167228f4711523b6e0e28cdc9c8b3f1c53b495388ba254c0be90a919ba3c5c2b4810f22120202663c5692262166c3e283fb106649ba4a9cc3f12a51c3613380cf0f4a05148a4870c81932d7413380e1019e340c1a380b91a061ddc6638a5b142227644cc86a70dea2074432886917861fcc407845d0c46190c3938a2d1502145466e83bd08c618dc8f080c9115a3c2409280311111331e43288690fe61ddc3f28b431c661f9c6634e33816202ac28a852e998f117468186f50c1219449e1840910a63b8c0c3911301010d1e0a2834696bb038406787a515222d746638a4b14be27c44dc89790f5e2f0c6244cc78f4a297c4f889b912f21f9c5e1886908ba4e1c6638a871ec64f1c34b8f1296bb033c3d28a9104ce038440e8b5d149638cc54387e50fce34d44bc89f1150e26e45e18865101e4e6a719c7a51522340c3f280b90fce1a9c37a8a4b152227c44dc89790c120a0440e86511786219443487f3101e11743118643143a0ef47198a710e4f0d6443b9163096e1c9c93c4e3388423f125aec7a5028a45241a38d030e1b02e47944347810202e478c42678f5e038406a80cf0f4a1ddc3288267132a27545068abb151e2b2454e8bc3068e1c3452c49b187a20d643d28d0310ee12e4259820b040a0834040850700ae0bfc2f289a1855a09ec04b470d89c61cdc59187e50fce416c11e889d114224ac70d855d109a0da47228888868f2b2454e834714da2f0c3f287e7141a27544ca88691c2a11749e38a7f198e2aca1a3cac90eee1e94547873717862c8c3f282f1141a27544ca886510d21fcc407845d1aa232e41a38a7e84cf038406a80cf0f4a0a0440e87771342099c74187af0e6e1c344cc89d915222a7c5378a5b188a0bc45ae470d8f5e1c345e189b1137a27d44be8a61149a31261b284170fca321c3f388691e36376c4758199031e0e1c11e82c093631cdc5e184e3188a00ac3f28f7325d221a43f38e33275a291a386c979137227c452f8a8314961f943f3905b2791099e3d28e830f5e1e94140881d0eee1cdc133899913b228445488a9f14b6138c6228245047a42bc2c687ed128a252c70d8c4884cf1cdc3d2881d0eee26c43f28b43197a4ba45e188692536099c386886917861f9439b84e3188a0bc42488e3326f629424d8c7370f4a0a0440e87770ca21bd468187e5197a2f0c432886913622d0c97487f31db627d458a8a4d14e61f9c7e3c421076e3f1660484631dc63b86049819523993b6e22e8b430fca1cdc2718c451ee60bc42488e3314920d648b1887724920ffc25b85e505a640a2719d05b047a227470d884d1bab0dec30a49b1950611744f889b912f21f9c24893b914e126863d780e101aa033c3d2881d134226c44ec8a11157a2a4454f8a6f0e6e2f0c62282f110d2117498b8f1b198e240455a8e190fd926c64d080e101aa033c4d883710f4a262450089c915122a5c53388691c2a11748fd8cc7155a38649bd4cc79a0637524d8c9a106e203843bb8737178626c43f28b43197a4ba4434929b198e2a545308cc98fce4f1a663c8690fca1f9c248937b278126c666489a101c2033c3d287771a06331c040818717862194434880f08ba37544d88e3314c126c639b84e3188a00ac3f28f7325d21f9c6ed89b0998f0b845e1886510d2203c22e8cc71362385453989b513da25d43f293ac936329844b889b113d2124452e4cc786aa331a664c9a106e2) (q (ReplayFast.packedGroup 6 0x30a44d0820f0101332e0d381a9072d083e03d825b041e332c05181cd003e19cc9b985749343191c029820904061cac04085e104b60e5417e89a0985319f49218c4104b630a26b3ca19143637ac5144d6195722af453c87f9152e17dc5c687e310ca219c23085409ab7179c89b8569240134e612d82512486360c95d4cc79096303265cc3d108d60eba648c3831773030c0774baf8bfa03b25aecc090cfa189257ac64512e520ce2fb8fd48f7f0b342024323864610022e7c3511026409224dc44910c10d1e00d8ea68557458c23684b68483387c42640e1803a0422067c3d704b60ab2054c0a901c2033c560824114da200c4638af4848303840678ac11d12455c05440cf81aa038405480cf04821b347e586cd0f4a1ddc24d82ab180a4c8a155c6cd243e0d1c99182ab10ca2ee437d911106ca21a467b8b4325d22f0c5028a991ac23c6a1a3d21f0cfa2c1c35582e1068d126e366884f0f4a207493e86b1180a455c05c8bbf10be18ac8ae80d90af24a6c67b8a7b14aa0edc198886910ca2f0c87f434b8bd62102155ccf71515090607080cf0f4a03543bb924101c21efc3bb80d5019e1e94054834b243e0a0432888330482200c24d8c050cea4c7431581a1250e217c6fb911b08124ba46198cf704da0aac1d780ad015e27b41d8848e8937194440192e90b9e33da120c83301c21efc3bb80d5019e1e94054834b0482301442b88712545090690f82811532311417891e915322634502884f103a19445be8aaf09360902419c0e10eee035406787a501520d2c5458cf716fa254a3dfc0a90eee035406787a501c20d2c58787bf0cea19c442b817b105220d442f843f22ba0fec1fc8d830ac233dc4ac939700311efe0548777019e1e94070915712a6251c431923c8b9f0aac4fa84ad89c63dca24dc6950d2238321a5d21f0502194433e86b5160e1aac35882e1069649041a3c84f0502207432892e904824a6c67b886917862a2c5578a9914d2126c78d4241a5d2254c2e792e909c631147b98611068e212c9748b43155e29a412086d90db60dc4256434ba43e0f841a58a01246a2a2455b8aad10ce2dfc3b68cf70db20c4c28785d30e4f23ac47e8669861a30821a5cb4325d20d2c94d8cf715162abc54c8e1909c631146c38619046e295406c84a086974ba44a9834b0b9f2a644fa834686974ba45a184e3188a3dcc30c8611046e0364425904504820d1e40182aa8483138c30c8aaf14aa361c0748d390b9e225c88b40e1815209040708347069602e433487270ad22b2c854882b19711c9e334915e868f033c070824101520d1c1a5ca6d1c2a2bd21a3c7bf02cd038612080a9019e035407083470e4e0d2c5334727817219a48af807d00fe2b2c41591f68cd32c1c3349308868f1c9c05c834710be215c3158833105206b45658baf01010d1e3d28cc70eee1c9c05c8d5b16ba0d1c5308e15276a29ca1a3caf910ca1fcc3d79359068d26c617c885e868f219440787f325362f0c434873725d22d0c427881d068e17bc0da8ae5116e24046b389b1270e0d646484d5b8e4e2df2663c727017221a422e8de316bb15a42cd883310ad1c9e33492a081c3090405480cf0f4a03545ae80e11d050d2e70a8cc681c31ddc3d28b5d1f56356c43287f310d2117407090c30f5e19d433885690ade2be49a28727068f17bc434845d10ca203c3f98bc325361cdc9748b43109e20741a38e151e3622dc4808d6713620d2c5384d67950e294461f8d6189c634e21a3ca5f225a31141a782f119220d1a070c73701c1356e39b8b4325d20384355929b160e0b8433e87af109e207443288691786203c6b39387068e385478d8a7714e6126e45b890109350d1e94d8a6514c2297470c8fd120f909060548347048134e64268feb0ead1efe1aa87bf087e3a921a3c0d50152033c1a38e8e9a07056c95a4cc79ace29e2624c40b076e121a133cb070d6a099a1a3c6cd068e2d7605c86b10cea19c442f90c310ae18ac2b48829102e4d1421f9286868f3eac3bb87a516ba0d1a61fca6506ca29424a9c6d5150d0d1e4a9923d068d2d767d587a50eee19f41a386d523d62a524a9c6cd0ce215a42b785ef15f219d40ad90c3068e1cdc07092e916861ebc427881d0fe6218c2d7880f268a254c36d8b5d09c631147b982f111462f4c5728e231176253424d4b5d8cea056c5308a4d06ca4ad4731887314e526c65a18737188a0bc4711849a92a729945288ea7256a0d3c6488a768e4f4e4c1a58a7289371cdc9748b4309c6311430886190fda17f473680690b9e3b1411e8531025a03b21a3c6cd0e6e03843d7881d150e2a0c52f83470ce215a457c8a4b06ca213424d88630c5e1db224dc3650cea056c73192b51e890d1e52f86b5160e0d1c433845d270e0d2e5a783d120150d1e17086db0db227c439b92e91686213c40e880f17a62b944a6826714960d94426862f1cda2ea410d87570b161fb2133cf3f048d03863df8167087e0d54166824f202a42d44d540a98eee035440e80cf0f4a0384054920324820a048cf8bc30a2a3374087803b0fca3dac5a187e71c6632f449a8ba910d209b422e81c5075e00bc0498ae507620f3453d88f7110e44441a584210193065460f40a981c203540648abb15920d1c55980a914da2f0c50689d5132a21a43f28cc881530d1c064826701c2033c3d2886510d2) (ReplayFast.packedGroup 6 0x120c06a80a90f521e9c06780b30c4a014c57e87f90e6e11ec14087770cfa1ad458382e11c5e4ba45d38b2d0b9217cc41386ff0b3a0c1c672424f8906035405487a90f4e033c059862500a6099c5a685430c8a14fc1278b4f0d6a2b2a127c7f90eee2e9c1368b430e6e217c1ee847b024219f458382e106a6093c15689b315ee1a7c4d1cc3915291a7e4d186d51bba310438081910d3d268e4d18a51216a17dc6e08a64969b035405487a7019e02cc5a68c350906035405487a90f4e033c059862507ba014c13386b5160e0d4c5d38b2d04da310c2f982ad0b7226cc3e24483815203543d487a7019e02cc2418abf0c4a48ac67b448389062d365a786b50ad202e42cd8b398bba4bf2241c62509062bbe915886489071894558899114121cdc291877715de191454d922b24ba120c42f4aef901e20343128ab107ba014c42f89d11412148c33e86b1153642740aa815701b2078c30c87010e0e139436d8aee8c4b0f7402986ab10ea08343238bef16721ba437591ef1b7d02ce0548b4d016602a46a886249b0719143114d5181aa02a43d386471aa21ddc3d48281169a487c381831100a6033c3e48a7b165a231c2f3915d14d12d3606780d501521e9c5a68ac514fe35446c1887f1b0f361c6ffc7f91afd361e8ae86b510ad360e35587f901721c348ae8d7f918e29b26a8c0a91aa221fc6b0c859019d35467be80ce969b02a45a6862590fe189442b80ce9a730bfc17e82ac969b035405487a70c8e34e45a686250f52014c13380cf01721c348ae8d5108a208240d683d502b1356e4348b95972e2e526a8c2fd05fe2e9c13683d5055934e65a6862504ce033c06a80a90f4e295c05c90fd122329f4386915d122229aa412ca7d14ae20942058a6a986b217c0674b518202399a596c7770e6e1fe405c8b2c969b033c42f862584ce033c06a80a90f4e1ea43bb86b1160e18945a68409087e0bf41ea8053055a41e4412ca091322274453e8a57153629ac39b83b708be0d94120884d047a39b44128c48969b02a48ef80ce95af16fc40c491188be102c1b292628c4b02a406786ab10fe30d2133c0a9019e03543d48ad701aa02a43d38267158a033c6b18625122221fa133c0cf01aa02a43d4826715af111c42f86b5160e276612d925484cf033c06a80a90f52276443f826710ad276606786ab01aa02a43d482810eee276490f83110e06217c21e88670f924c4a4ecc0d501521e9c06789118d5602e4488885e9343191c1ed80ff04123532488c6ab1e7e1c362f38aca8e070c4450489d114fa2afc48888648c4b44ac42b41ff922233da067c0a901aa033c0ff854195720a863fc921310c907fe06780a901aa1e9c291877703fe1f6c9a9420f95ae21b20ffca09132227445638ab124561cdc3f28caf0fce2ff465e939a819f02a406a870315721fe4432870301aa02a43d487a7041e2af455c87f90dea148c3bb86cd019e294c0ff8a2505421a9c32086751e3e02e431242a18fc61b945008989152e150482d8c1309161a6c4138887126640720ffcabd0ff21ddc433845d07ba191c029820d02b2055c06886cd03fe1a9c4d0810101020d4c258867522c6075494341ff8fc61b94366810b0a821ab4245872d0b92209a067c70301aa02a43d487a7041e2ae43fc80cf03fe19044d0902b1cce49a427780fd129d07fe55c87f9157a219c22e86e50d9a07fc53389fb0fc615020ffc3d70862426469c8e8503fd033e1eb877719e208343238053152e05640ab85f701b2043c30a918709ae142c4338549019e11742f382a122fa12c2381c20f015203543d387a90e1a276456387f9174e21b456b8c4f0e062a7a56bc45d1e31276605480d50f4e1c0c4ec427784ee470a4ecc0a9169a1c3456387f91422276439b80d50f520a044db8ba70b5617dc373888a93b701b44a086a2819f191c067488b90ce213418982251115033e1eb820d00a605642a480ff0b92179c4138081065e033a386c0a901aa1e9c381870c934313e4815470d841e02a4386847b0eee32f44348bc3169a1f6c4e8899114121cdc92e8c4f0c6e21340e280c726fd1c360548b4d0fb627444c88a090eee1f9465e93ae89230b5411a420f815203548ff87a7041e12444d093550eee1f6c504899113a229f4558870d14ae0edc5a887e51e4a2f0c3f38d35197a41f2386c7db13a2264450485230eee2d449d580b915ae28a2248c20f015203543d4870d09222af45568a79152e40cc52944918152083c3bb8b4d09224d52386c70d1343262450089c915722af45568a790ff21f8c43388650fc211849d2470d8eee2d342488ac7156a1fe45d3826d012a48b4087886d079a1c32248c7db141226444e88a7d15622d445e18490841f02a406a87a70e0602a406a8777041e1b346b08737169a4ba45fe8491968621944348f710ff2203c5048ac70fce1242107c0a901aa358410780a910f603548ff87a70eee2d344d08b3903c61cdc5fe92e9168617dc42689db158e28445408a5b0ff226dc750836910ce219428b888508c2174a4edc73725d22d0c3ed87e5197a1f9c5048a7d14ae35441db91be93431cdc33e924305c217dc626802d09ca137c62092e90e6e26844268a1114b60d9c4ed4c29876e285a4d0c7db10a629f42108a56841f02a406a8d6101522d3443d80d50f4e1ea41e68c291672332c6ad8ccb169a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc891432386461012893c84510760c7c1ad462590a648c431251238efa2c8a88dca270fa228922f9c54f0a9a16542f95119986629ea88bc85f0b36457288acd87187144262b78678a20f0b5494787c3102200640bd8405239e4232882c2610eb943fe846908f072e098407f80809e7b3cf405cc76301721d7281dc783207543ce78b82d896eb145c5ba41f980a207e427450ed83da1c026f2cde514b504362b8810ca1d7145c27350e590ca1fcc6c550db81660e0286cc84d18ae2c4285ac87706a2204c41e50af87aa472a4aac017003600644aa50a98c02213284ec35304ba2bea84cc64704061cba6a9c6470bda354a849c0eb0d2a184a78cc0eb0c252bbe78c8a6c913f211c577480b9016227a845c7e3211539c60298e70a0fb1bd406f506783be419a83dc77d247941e62fc91829ba310ec84c4c27984e37425f5c87117d6335442b4f139b923c4a58fcdc9163d39c63228e70a04f02bc81350678142476a812c87721c91c6e38d9024a05b1dec65e4f7f8f123dfa505c3711415173e38d85cea0571dfc9d05029813e4bfa33bc07f0ced407639f91f0a03746f40a94c4b8cfe312a80ac87721b52d463218b508e3f1d0c38f4fff82ea4cba7f5c365267d3f8e1e891ee99270eec649449b90e6126a7e7c3cb17c13f3605291269f8f18848494e3589a238d257dc3dd15f53f1605680af091d1b5e36b81e90e013df63fe904f0edd3d163fd8ae490db1184407886c9e3329fc778d21b1c293a9e05f82c080ef142c03b4ea599f63cfa747c07f15f13a2612f9260985b180c6164e8784b21d72741c5990eb5398e28b8b9c9c8b08dc1ce4e439bfa306a717c75d0eb64b4c711d2a708261f1a10ac1b303a2085270fc50b0b92151a084c0d303420422588c84b16220e5a70cc5971089380e22291289b8f2a646ee8aae9b0f1fe455c4d678146380a4bbc9771459358e12c87629ac300649494d518b66163c2f84711802e1c42688c22f008933964018a8a98fb200c54c4c4385f60bfc25b40b381d602ca61ec5bf0ae930d655781f1144d2d3612f90529687113412348efa35629f20dbc48709120c140db88ee96731cdc5294b2d94d6297c5f48a6895ef08243964aef8e821d0c44289f31de218da565c7c305f2115a0edc1d103b6055a4d6c3d725e1268e1a984b092ef2a7c6098a5a91671f0c1668dc691373c1c20b912c81ab035433a488b97461f0c2098762904b0eec4eb47a99c6627c2388c0190036253a386c62b139e0e6412a91488c4b330c561454194be494460641ff84161cc206ad2870c55033e2b887108167038c4bf40a981aa02a43d487a7019e02cc0ff8540890715a463e41ff95721fe44e48a0105021ddc0ff921f156e219449a89271a3a16ac0e488b283ff07fc53c88750d5602e438691b883ff2ae43fc88c714ce1aac05c870d22bd02ce05480b3158a07fc6b142679096392a0ffc1ff019e02a405c862504ce1ac4315921724b215a499a426783fe02cc054873704ce29640678a9d0906485c412462583fe02a40598ac5019e21fc53f8d871ac1120e0598a9d017202a439b826714b2033c06a87a90c4a120c412ca6d0def17dc6e0462583fe02a40598ac5019e21fc53f907b1bfd07fe06786ab016602a456280d50f4e02e4386885f131e45746ff8a7e83f3226c49440b38166099c06780d501521ea414087a70eee02e40fc921f0c4a07fc88387030dee18ac78f8c110ce91bde3e48ba725d22d0c5138aaf15320ef44d180e900620c447178c75251a2e2c37b86db06264db4743470386222bba0ffd02b220e1c0c42f840903fe10dc3e48a2715324a5c53441ff8e060c445a18e2f25d226dc5d38825077a41445f281ff178e137c63a897725191c0e1888703153611ec57b4625815207e406a921f0166099c06787a90eee19f435886ab06220a0456586251116268c688488b93ca26b44db888b174d2b2e1888281220e2b2c23d8b1515ee268e4db89a315fb1f245134af7941226444e88a29157e0ef4926886495970c443818e2f25d226dc41289a303ff29cc0ff8a989347302c488c62f18e9209650d81ff144d07e605c80d501521e9c0fc88250ad22ce456548258eee035405487a70f520a040678267016602e40fc92591049222e57b8864904b209438690fc904b43f439b902b25d2217c204915d1ace20943fc8ba71c5e0b444888a5d24a2262c5fe888a92230d9459648259222295a312ca091322274452b8a2915622a6c53583bd01d20d944268241070617ec2fe823d048a1054444897f11421a4430c41f98e6e02cc13380cf01aa02a43d482810eee19f435886b5160e1aac97481f9169e0d4c31287f9174e26dc71789a310ca2bdc60986d5144507e639b86ab25d21ac433e887f20f620946b387f9174e26dc71781f915f92cb650192ac95fb2bdc68c41f998262a5453981f914c12bde2d58a510db622ce317888a8c4b295c54d8b090c491a7e52383bd1431189650489d114ae28a454d83bd01d2302c42582410c3208dc4bf8301183a0b345354483886e2c1c1a98c3d1d49093e6e08a6c8167093c24187f901aa02a43d487a7019e02cc312869f0c8a2e9c4d1826d0f922abc36a8ddd10da043c22e802e8d3f02a406a87a90f4e033c0598483049e02e431283dd00a61a7c3118d110f922cb455785c90daa22cc6ee469f849e) (ReplayFast.packedGroup 6 0x2bec1178391008a21e46184d0f84ee19143238b4d074e0eb2654c13907ba03fc1038d1293b311cc654454d874e0cbc1ac8acd19c632742fb861509ae184c2a5813f0d26172471d8826874f1e9405483a6875704e402983dd029e0d3404c839115f501161ee8053249a011404043a7993a4e148948dac808b0f7402983590bd2284c2a584ed008909de09c83dd00a605545f783a71aba036408181e30756343c13b89d9015215324ecd39b0a9b3e0c2a685f30b2a493404042778272357402983dd02aa03d4687820104ee27640234d0fa006014c1d38d0f0152478c1a980810bba158498c8550a3c704e402983dd02aa02a407a83a705662bec117804504b6146c8f180809a1f0eac09c8d5d03c6014c1ee815501ea040c06c8bef27364e7c5af8d0ea73f0f7402983590bc60acc57d854f045e146c022539b8f461e94687cd0f193a4e148948a930c6a00d2801c3ab0272014c1ee8155020603648018d9b0b8216dc3d187a5273e15229c2d1290e02364454f535d8fb62a9a801c053027235741008bef0de109de128827700310eae02983dd0272055407a8103074e12a462e8d5d04020eac28d89d98b6a006a1d5c05307ba04e40aa80f502060e9c2548c5d088e0eac4ec8080875713b42a4859710bd0e9e1ee80ff0277081c6a64139874e1e943d183dd02360464801938501b203fc09c83ab26ba4e6c09d939f89ae2de4671539b8bc2179c6df8471273504ee02983dd02760e9c08c9003270a03fc09c83ab0f4a1e8c08785490a1648321d5c447245e0a9c1d584b0a6bb400c1d380a90f4a1e8c087935ca727146c2a45385a0060e9c05487a50f4604ec08783dd00a635347e781e3041a343a801c13b020618a44d6859915e9343e64e8d0f191e2a4a687cc9d230e323c2858aab1b22400c6878706a6bb338c6cf8c4ea41b461c67151298bee4e4c30944a984a2111c90643a7823604ec1ee8053074e4e148948dbf0a360464254512987ba014c89443a782760f7402980f501fe04e49cf935d074e153428d8dbf22530d34894539f804212a21d3d35d09da45f40408353074d4e6e8be89a301014e662ee854aa72f2a9c6478ab082770f7409d8b4d0c8a191c0879399272e0e74204844719c632748358094a7330d643d28afb272f097c322813b0c8e043c9cd9399272d4e6e09d8fcea7331e941d6539799c6377464e53939b2219fc55543a785660e9c2584099814a02841a682b3013212c29c2c3dd00a635342a7854d040e1654738d17d23ba0202254c04308ab094413c82b0875b0f740298397073226b412883ad05660d34252814f023636fc08c80430a36478a1d6c3dd00a611541d6814e88ab0f741cc829b04a20e5c2228443086226b45f08b5f00a6083410084a9075a39c413d857b012e177422a854b0b864e1222ac455225e211490053858f8620f490050f1877a0da48784077989a00d437f84d700ed4dfe2dc85c50e652bce060819715e525fe4bf8614a6fb1d8c1308259225e164c040537b90e2415a996d32d153935ae6b5883c9ac3006c6b0537382ca0b029b8c69b110d4da63eb87d91141256600d8017003225629acca33078a286a2f7c79f0bdd436e86d8610a117059410e83f28a131f8c284908a9b130f2c6c4535395862b1c3c08b7ea68b05941f9534185ee0b6299fc25f07b60e52369c5190da54ce608a89668da71b4c7325335807e00ec8c3532f8f2e1e6451a52dd81b241127d8c4e111c91e3e3c78ac525ba2ae23c7c78f1f62290a8fcc7c915151e363c68ac515721e44546478da3f21e34547532d951e138c55d51f98f1647e298ecb5f14814c3e3c08ab0a61b1d7412e80809d4b097c7529260881b499419a8887081a121a982c03b192d4c0634985f7195e31047328c4f1cde1bfc380859f0372048c4cf52ff8f0a2a1a16dc2db15353ef654d8fbd15054be654a8c59150d4bce6208a94a5e30f54029912a9f3327947cc89e0a5cf014c7c152dd8f26290295dcabd1dde2912576c08115da05fa7a9cbad15791d7e3d1875e9abb0f746ae4d839b063d4a956c5890b061bfa955cac30e722af294bc0550a954a4e18c841297572a445d58abca07717549b6903b0e6e47cc3ee876d060e227428988a8a51741ec5564c2d985a2132576c6b115d93d9e4548f66a5131d04854527da47a1e143c38b5f14693e3e3218f8ea4f31e043c28a8ca4df2a243c28be6a4c71cc432192849a970d4c6a5524d86aa096c15a4c258b92309291ec77b0f0a2a22918c08110be486617f875ca40712d498784b8a3fb095c3ae51f98f2e2a223c6c78d157547c653792b515010d262198349096147be1aa883e9953080465451eb8f221e4c51a51e988420e0a8efc4a108720bdc20251db83e2289272dca7d1cb62a028ebcf550f8946868d089cea39f0d6c41f51cd90a61f6c93d50f3a1e6101a8ded1bd1535472e54687f715152bf657e8a28a3872a1c54690b3151546fe6798080a37b1fdc54c51b9952e484c73251ad89f645728d5d163096945ee03f86a922f5467e7688a2c86370c6c41e519b86b60bd417e83fea30701bc33a5155863e0c643e1514d86920aaa768ced114513a168318488821b04340bd8e850c62026a086c0a10146043289cc243048144de0748386a26326344e68a0511c944b64c489c914022392895c34f225309ec1595123957a)) (q (ReplayFast.packedGroup 6 0x40a478385ff200e016449d89551c0a250a954d2b302ce3b743c3801b0032005c496891d0dce211c74a862f27193e163208f84a00f1e1c28a8cdd0ee207144f74d6982ce3b74959878719ee18bc49a47958b0219920b3d007016e0a0400d8019002e24b448e80371b7e025c0b3879516b24aa44ac92db08ba117c231846112860ebc1d883d5079a3f647838c0908423a545f2858d11522b9447988fd1e62207498c933700ce35a299bc9390b1a227435082f121894c662ff86dd1b4a18dc263855a9e63006c00c80170046206463a87f9249a3cc296dc0190036005c43393370036006400b8037123a24b49599007016e1e545ac937710d21b3496d847921364aa44ac8167068e3c1c0a290baa5b71e545ac9007016e006c00c8017125a247401b8dbf012e0ebc1d883cd1e4a3c1a954cd1d0f2a2d6480380b70502006c00c8017125a247401b8dbf012e11742318461075e0ec41ea83cd1fb23c1c21087cb1d2a1f5c3ec88a9113a23cc6b4c1eb183d1e5680380b70036006400b8795004635a422f894310321fe443286dd12764aa492689589ad3006400b801b25b61e560b38347200e02dc00d8019002e48bc3ca87f31ad148be22f93188f2b059c1a392b3200e02dc5f58f07076e1e5484dd06d1b891e5643886ab0152218441e84090f2935a605b801b0032005c463931882cf401c05b86d5267a30e46b486f50036006400b892d006e36fc04b886908ba118c23083af07aa1bc47ec929f1d2a1fe40f8895911523d343829179126217640b380791b8935a65ac8d6910c62e426b4c7f30dea02dc00d8019002e24b448e8037267a21a4231922f1e0e1bc4604880b1ad2426a803d007068e006c00c801720ee4d929d5ce59133e1c02948c5ed0f4a153a803c01b0032005c803898f1335210e1ac87a51085401e9d680190036005c427900725222e7e1ac8877173d401e9d690071d2a4eba803c7a30032006c00b895927560d6480353afa75a1e8c95985230dea006c00c8017125a24749d5832f06b20d4c01188190f021fe43f088271a8e175c04087e31266061c44353ad92aa4eb40198dc4a75b006c00c80170082025c05493ad1ac20d649d153ad8ff2219c22e9364a757006c00c80170082025c9d1c3d105654e86080820902a14e7e2f38d74a7371aec31353998bda15229c2cc9b00461fe404d809f013a30e443283470dba3dd449d438b8036005c00c8dc51b7e025c836886508ba1fcc1d791130ff235843e08e350ae61d6c3b1807d0f420604131838b080136f66e285ff0da21bd41f087af002e006400d892d006e320c6de8681171a41b47e08035062e071457288fd0e6e145c426855b018e36926dec3471b8a320c5b383170da2005c00c801b125a00dc72c870103762b945c98fc10bfe36f43305319a2ae250a954c0170032006c496803708c6118495987810e7e219437287cf0ede2dd43938ae4a49b1f0c16691f708ba01f40ba8c5f230548be37a8dbf0036006404b801724462e4422e845f075e250c1e78fd90de21b546368c391006314c4d587f31ad325644598d68a447006c00c801720ee40a24d9c6431d51029e4d980a7055948760738612a0f31f6c55547b590960ef41c1470983621d8c2cc84d1243a0202254c3d705510eae2fc90410c220bcc0cb858b113a224403688bb125225343da870901da0de41d584a910991c2600580c10e111ed62fc86110b16138c26c87eb075603b406080bf109a1ed483c43ab8c22162c58483ab1105478e00580bf20f22ccc8d0c5a70ab530d661a8a7a81a3273c06891a0a37317dc54a50ed95462aac3e88aa4a00740fc30a8dad9522138c55e4cff8bee33fa688ca810d1229ca603cf17180e1002687c6bb255132a60d481cd04252dae93b808096171f745854b1784c202024ecc23707111d16287851315cd153634290ec8a7f2ae450489d1154e420455845339b222aac55a867f153d12a67e1874487573a841b387eb069b1d1c426427789f218b2107c1dd0de1052667d8080827311cc58b4045995209dc3228139008a111c107853f0a6e0524123808082930f745f085b501ea12a462e8149088e0f7491782a7096211cc5b5801a841f01142238ca904ee191409c83dd00a6083c1a9834d01020eac07a84a918ba0e9c911829b075b11cc1d743ab87ba2f82107c0451f9e32a457d825b01020f7402982b3008a111c13b80f50292344404c89d9074d011609c83dd008a036468981e3169a09dc3228647041e1e940548c9d07562a7c555867f17610eae6c88d9f0e010e9e276801b0a364e62107c04501b20eb2022cb810272014c1ee83a703c6053c07a82770c8a191c1d5850b008a338c64e85f70c2604fc34986f9157a38ec04a820f174d011665483dd06b21e94509804515f6008468843ab874e09dc322864707ba153413683ab06b2284a1d5cce3193a17dc30986f91cc90e9e13b86450c8e0f741d3850b07562d342998359142609b42a6c54d153a2b245598c318d2631022a6c54d0ef646e2299cce3193a17dc3098e650d2648b21d5c277074e14cc29b850b0c8e0f7402980f502920eac5698c3104a20e44023851b00362764159835910f211cc25a49d985362762618c6450c8e0f7402982b115f609b41ac8acd0a9b2ea48dc43a7970209dc687814901ea32a4322864707ba014c1d3854d0566) (q (ReplayFast.packedGroup 6 0x31768b1846f096d2e2610686471ab92bb654e868915512b56398872f0bda19324d5cf1b20122b924cdc875169e12d24acca970f162a6a4aac2f506b9253e01092de92870414040493b8c823ad2496c7871465247632380532521245e7c48eba9137040c216c64327350f7e11e800900620e040cb8dca87170f341548cd7177d0d1e4428e6d097e18520d4c865062e21a20b3c3dd171105463d18ad881ab1b7462c40b790ae1d6c2cc8ad4808310f4020404798822a4a020d167212900de3688e14803747e45444019870a0e040cb82f30859005e0b38edd2566006c00c8017125a00dc3c380d5016e011c22f846308c2250c0208e8d1276054436a86e5068e2f4c49b81a9133648bc01188191dbe49342c3895918de175a0d4c0d5016e011c23084630036006400b892d006e117c0a886e515ca23f447592b302ce3b743c380411d1a2dd47ac81a912b21cfc61082e7057d06a6959801b002e0064023845d01aa02dc22f8943123a00dc0b38edd0f0e01047ac8b7508c2118c49681510dca2b94442860312021b541a386cd1d1a24ec3d78f31217645ec40e82e1274e3c1c6048e050b1a36bc3f5415190ca010600d80170032011c06a80b708be250c2308463125a00dc40688030ff2218c57289591ac223f40208dc507163f042ff894f0e6e36f44268347018e48bc98c87e516b1010604b801b002e0064023845d1b7e035405b845f1286200c4ac87f30ff2358488987c302ce466c1d7804123ee01f47ff93a71bc64f0c603918307be06a437891b702a11bbe9568610808f006c00b8019008e01045a38867172235841a386ef20da24ec054889b0ece145483889551f0a26aa44dc0170032006c5a3886910ce2e5c5c886ef20da24ec054880f125a00dc3738ae5068e35840238041123a226c4aa85ed1f0a3e0c4d5864720e2461c7ec87430e820444442489ba566059c76e80d5016e0f043c38867101e2e5c00d8019002e00dc4968869168e2e4437388a311a634744ac906d127622a41a386cd008224746df87111fb2226c4d58b570d4e33c432186711e0e4e842b48f2515da266a44dc3c11fe63de40fa889d066e1232377c0190036005c44d89ab2566059c76e878710ce1bbc3b5884b10922e441a3880f0fe62d1c6b08b9710d23474023892d0082247401b906d0dce461c49d8ae51146031c05488fd118627bc08a871112aa17b42a5883b09ae21c462684cd16b21a6c2ae489ba566059c76e878710ce1bbc3b5884b0036005c00c8b91068e203c4348b471ac22e5c023892d008200dc83686e70c7624ec45180c70152230c08a8f8512aa1c4602591e08ddf2124959801b002e00640b38edd0f0e2e441a38b471ac2011c02087710dde26ac8368515127625540548f848ddf4acc42481671dba1e1c06a80b707821dc400d801700322e441a38867101e2d1c6b08b9710d2011c4968041123a00dc7f9906d0a2a145c373893b12aa381457280a90bda3c1c2a58beb09ae2d6462688f926e1035600c801b002e03544cd86ef128610dc3888b4720263582388c7110032006c00b80d513361bbc4a18437131e0d1c809802310321fe49268c831b891c4600d801700321bbc4a192b302ce3b743c389591006407443289171a391bbe95981671dba1e1c00b801b003203544cd8c5d1e0e0eec83e8365068e21d45b68dd31356253c39b913881ab11ec00d8019002e03544d586ef113640a4911845d068e219c68e87f30ff225648368d61127621dc0548d6b1e291bbe37788671a3a1fcc4ac88690d9a2e441a391132176426a377c0190036005c06a89ab2566059c76e847b125a24746df809708ba1c44432880f205243e47838fd9247203a46498c4f0bee1bbc68a8e648e23218c388891783920f8423d801b0032005c496803708d2246c37280928e234acc0b38edd0f0e3d6422e87111246006400d801701aa26ac23d891d006e36fc04b902b04e21dbc4238741205243e44448f071fb248e40718b091dfa185434d804b09d11c4600c801b002e03544d592b302ce3b743c3847b125a24746df80970e223c1c1dd905b11360f846b48d5b10ca072448b827106121dbc149884721f208fc7ec88a10d36302a48bc91708d1356e00c801b002e03544d58d69125a00dc406880f10c622b40e28c4e91374acc783905b02ce3b741dd801b0032005c49680371286226c02c8f031ab6219a388c47b0032006c00b892d006e1c4400d8019002e11748144d698036006400b892d006e1c464338869172e203c37388ac82ff2f0c40685ab0ee503566b492b302ce3b743c3847b0036006400b892d123a00dc6df809701aa3a540bf846b21f240a47ec8f07217e381442687370e224e144aa80330a2a012c49d852d015237f2702c84906ce0da444489ef115a203c3b7417f8036005c00c8609128605fc78383651c0905fe23d801b0032005c91183cb20520d1c6c9845d02fe21a483686cd16ae24ea702c01b002e00644a192b302ce3b74496891d1e0e226c1dd907d00b23c0c77440d59ad21d04005801b002e00640b38edd25661e1c023892d008200dc598851716ea24d431d863f0c6e1fcc3fc880f12b2325c36686dd0daa358449d8347015222cc3538f8501aa255426b8f7e9ad3180c30092a918ea2f0c4348d6108ba4acc0b38edd1ad22564423847b0036006400b892d123a) (ReplayFast.packedGroup 6 0xe5a5ddc1ab096d2dce2fb8b8c96531a6c21085f51152438c466933703e9252632393711561151610686470e590bd63688fb680470bd452b844710be0bd452b8447072a08dc5f0884f158a212c42489d1132219f42a28a6b06da0dac6de8ab116521b0c66b86b124ee03f493482e104c22a9c5208023157212f43c988890eae2524368858b21621fb2594ca9b05ea295c5f0867d01b232ca2a2cb2910ea2ac42358544808306bc66b86b101fa0bdc02045458cfa212c7c28aeb05ee056c5838bcb154d0bd61b28a6b086e11ac4b18f8502b62dcc43a8ab10a8a19f45dd82f50962078c9158700977719f45838cd7154e2a6c3688b328a8b0d942a249618cce36a42ad459f8dea48aa2a2c1e714d514fe7a690a280ef4d243228a9b1bba043c9b8925d0dea0f4c03b804514ae48ac732853f14d610dc4b18d171a26078c68687008a7f37c46e0407787a64d243228a9b1bba043c9b880770a7e1bd49158cf720ee2afc67483ae8a7f2a6c37a922b19ee14fc55f9077075e25841178bbb26e901de03b83d326e24d243228a9b271a191454d86f50152151455393970d9e19fc0878c410e0203647e4407787a64dc49a4864515361bd4103859f275a01dc55393970a8a19fc0878c851881167e07f8fce80ef061c9d78a4126e24d243228a9b158a1bd40908a0913a2264452b93ad07762a9c9cb86cf0cfe312c03b8035189a2c243808ff50092167c76a8eb103720a6414a8307192d4ebe520878715894eb69ba817512c54e368df875b00fe135c626867d24b14e163c38a40a6fb19f490b53718dea4d243228ac7153611ec915930183524c029b2c19303361c029a4ca8d24421bd40908a0913a248ac37a8c0d0c7a180c5e192710352071464b533d8206491a96fc15f11c94b6e3f98c9ea567111425852ad9c3a2a6a954c1031f754a4e0f78704a36306b417f839108a1464631184ff22bd45668ac88569f631f2c552433386663ec470750fb9bfa18525dec6bf169d126e03f807b0d8e126a4e3cc0d14690c8605180a11035047653a845f14c5035e06b809a80870474021431b86520c6a17ec20d10ee12ea119c79f19e5046617e81191da628c208cc11914720bf451d8da108d61b3c2ff82331f0a291434188530cc210240ad840284670ec46d0846b023228e41908bbd0466271a5decda108d604641d88bbc86430c844e34bbd947209fc4e3c3af1353043c7e0411985fa28bc1de8a151b420ec47698a3108d626a400e8119177a0ebc190827e93530bf451d8da11da628c423586d51352271c87d8ddf99ee28fa4e3c9a905fa28ec6d08ed3146210248b18437148a271c6ef85690b2228fc3e88a3d01521d6a6efc6710cf2377c37885b70b8a0fec2cd87c509fe3cb651f87d11479271e8358a3693530bf46d08ed314623cb433e89c7148a315c6d082fd145e3b4c5188f2d138e291451d89a923221abc89d8a36a323368417e8ed3146211ac8dd81751e5a19f451d83b10daa02041ab84b103c61c024e3c873138d43ee67a80cf26913cb617e8a3b0daa3cb217eca2f077a28546d083b1041a0bf443a8877148a290487d82271462266c8b1843323223b0c51c51919482490c3e58483147d266e258899b05ea0ffa4cdc35d06320ffa17eca15041a28bc4cd90fb097212d417e835d1ffa29041138a31086e29147ed91b0a1f711ac1138a309337285410691ed2322266c321913306ae12e423980170bca3a6c399499b942a08348c890fb133628da87dd0fb19a9266e50a820d232219f45178a45133612d42358c871461266e50a820d23da266c00b85e523224a4c22e849318a24922949c409148a285410692930971266e50a9191041a11cc4cd84b509722914204929385fa490c8208a38a32308348f68a2f25264aa400b8473023612d41d791910c8e190c6b7814f021706b4085801d04fd4646106902323214aa6522820d12d227842f287350e62190c36686e91e7228dc51c86890cc2197c429906d035216040e089fea52708348f6899b002e179439a87310c8616f42e28f39252612d421b8a310f820d945978a3ea1f7112487d529390c2124c74d499b841a11cc5ff899aa3db0d448f651f799aa47da948c20d0c8e1cd2926c743109a08943b8522f948228c40978a3ea44733545df4efb81fe3bea8fcc0ff079e0e5a3f8c94d0fe100465b0885710b200440d8937c81f303e404d51f7888e3f9a8e0c109072d46de58b8394a35312d425d831d06b946961ea91c0a30722a48bdc8f3183d459e71a85bf0f8503c609a8137017a03c289cc83b107a179471a92930f8920ae41588290e6a074c39551259022204c00b50c5a24a377a84dc331070a00c41c48369083e3eb2582cb050f8540c621090c4a0531664314500988ea40c2803c0a3014a11e27ffc7db15453ade5468eb715213f663e48aa29f13316452540fb81f6026a7c2c43707fd3d9e36d8f66961f430c587809a9eff345c6034f319996084278ac2d508093c0e407846510cd07fe43b81fe9c0f1d047034b2d965a29b2774c495235114ee29d8ac89dbb44cc8d24ebb839e1cb26f1c75d0eb609846e5c4ff0101371608286bd0c4d36f62238ff89abb35745514d6988de005a6b0cfc1155135763c58aa6813b1fdc562409b8136027204fc3d71b2645f45b5409d813e027400b4d5b8b1e1f0268ac16f0cf1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d4619893519ee347464183130a1e3a442e98f630e4d21be07b81548e33148c18d85cb243e2d549f08d6d103a21bc38c8caf17fa06a461c8dc921b248d483187e71f021c1238cc31b10de1dec7e544cb8d9e1a0c42982f30bfe18e49b287011e46213433081b9018e22741f391d4863735b443b87190bda213c5cf8e8100aa0c6c36688650fe6492441d8f3706a202a487684cb238a44cc32087352696082c00b80810b8235d238ccd6d25da44341ac831b0d9a4bb4434845d10ca1fcc8868d6d10ee492438c853c863735b443b847b243e213c18d8f2d22a24ba45fe910d25da17b499a83571e6e21143f980a910ca219c3b790ed27d609c49d1805b0d1e3d845b253359ada0c6c88692ed0bda4544427921f17fa3cb4740911b10ee4cd48e293a127464fac43284cb27d14fae0e486e310ce4fa687687f3015220ea9f2c7d919ee34747488934a747487c9748b5527c243645ac901d156d4e866b69335238a17dc9d75335a266415a886d151109e0a1490f8bfd1e5a3a0488d8d6d10ee4f84291804b0f564434197835706a2257c14b8271266a3e9441d533585e217242f585e51c1e020400b8755030e06d4896510d9d02446c90f8bfd1ada21dc9f08845107a4f642f587f306060cac4328867039243649f2861b07964f4a18dd10d040a35b47408877266a17b42f292ed00ae005c4278d6d063602a401990ec86370d6418d93a29a671a3c69953359ada0d644278877249221143f980a91d1a43b2886cd6d06b221dc29e845d1ada0d6443387f3249217943864e819ada21dc1069335238a190c9d090c71d023e3c88683570cfa17949f4870d02cd4fa66b687ab10a620f49ec8409065612da9d0cd6d10ee08343669335238a190c9f488650fe64e8439a8f3722654e8632188770bd617b42f287ab1ade20f41ab83510102005c0ee93a0a7d335b443b820d06b2059c9f3ce9b0e194cd699a86cd109e4f9c87684cb8bf21a249f0886510d206a4599865f038216a426590d8a7cf1b346b6887701521bac374801706a2319c41e5335841a04846b68877218e4f9c054933506ae4f6441e832b27754cd609093e7247a2d546b692430e6217ac04093352482061c2fb8b7321be2d629f3d2ed109e487c5aa90ed20821a242fc903f109a18440cb80c106f2138c0768ab7140222e49b44e81a2663e3a4e6c3410919243e204890e9063081443b88310bd63172265c05b0d1e214c0c686630cc2132c2d487b10ab6273474053e588520394429819517e54f8e0ca8136a7c31f943eb8ab6a7bf17042dd8670a7bb214424353db813e26b40d786caa7b320f46aa881aa7af170c41d43ab8d120eaa9a3c3572265436686c8ab70fce44c286cc7d90fa244b2437c6d5268d0a169ea828524764f5c43783b122a2436499e8f9f046e1024081921f10a619f457a862b24824b0e26b8756a1b3487c90091c5266a34142fb90d90cfa214434e8b730c4a083486f8b592482448e323902296b31f443f38a0511c921be1428f2d10de186a142ca45050a296c437c3bb24750a1656193d724020a1443b9122850b48041d893d527ae48ec561828510de046c5ac91ed253a0834961486f8e1a42241d7826d18651c362388473002d0a1614293d527ae48ec844870d24022b0c9ec886e8e1b480414285e327aa4f5c087870d107602a47e090eca7b317148639123a53e2ad2437d2010bc60ec4561883b253a02a487686dd186609b41d7845d10dd1c363f985c5218e4b0a142c3b127aa2af4548923b2112291428a8285153e4cf408182371dde135c3868d2921d90a165488bab050a448a9ebd3d9148a4f5c54053d99e5a4f649eb8a78a7b33cb43e88a7b27af0f0491d53d5a7ae3cb49ea911aa7af291451693d5878a48ea9e9c87722fa12d4259820b06ae02029abd35703aa00729abd35703aa0602580c6ff0e02161c5804ee1a05a3b82298c4e30f22211c3ab8243048a08f470d8895113a16342c386190a6203a402653d1a0c607da9e7c80d167d4f361e982fca7931b8c2318868a78f083443b8166a78710848204fd78e9e3f5a7d9cc410c222c247d953c1838a21a20f2c1e509194efe3f386d51e8e336c45445b78be2028c2db8140a77b08f41208ea0a77708341e984b8a7731e7c41d53b58b1a36c29afc6b126bd478e2d7830b1151023e2fc86610cbe478c0b1808f0ab54ec612e8cd4a75f1a7490e53ada19a1f5c44e83fd1012219a770cee111c945ee0ca917a91cb1f9481688e4a72f20042308866a71b07c45d0537b8db6418c38050b98db642e21d5c3ab207d4dc61dd87930eae482c70682f320094b3e238847324ef355400b512986d2038c1c24241908e212c12050c59daa13a2858cedd23fa03da0b5c04302d6035a851c6430c4e3aa407b503b8ef640ea5cace4d172940c6304912895e700a45794185876a40c207ec6bb26f5026e07e809a82e305c404d416b82d6026a0bbc177013503ce079809a81ef03dc04d40f581ea026a0bec17d0135034e069809a817702ec04d401f803e06120c0c01f0301007600e8180823f007408f4fc9943e28848208a2c9bf728c452e8dfb14d53d0e2fc8f4295bf014c56f4f6790ca3e1c9674df181b240fa6d4c0d9021e055268bcab5150207c45164c978d26302a642cc750db227ec7b34c4ba48643120b9c17301352f867438bcb81f2) (ReplayFast.packedGroup 6 0x214c33e86270c56135c63d8b27190e1d4c4fe86411ee531ee1de89dd18f627c43bd8e328a5b14b4775c9fd190f02b40588b518daa1c1256ec0d9070e08dc05c452d882e14b4429867d1db227d44fc8add077a2774054864313662d448588e668a5b3b644fa8c870d0627f42968eeb15bb3b644fa8b2715ba08dc26b84fd0eba1ddc7b94eeb941202bc05883bb13c205444f887970ff2209a296c52d07760edc1de89e113da27743d0835910ee4b3c9dd452d9db227d464d89f101562c9c56e823709ae13fc27b875d25d6278428a852c9db3321c2fb8365082e1a244fc884d1db2038c1c382370e9a28040548e270ec93b661b2884d010a020c02d8ed9119223b40b2822b1fd53b661b2884d133a25748344eb38e9a3baa71cc4fd0c8218a24ebc3b9082e0d941c180d91db22f944eb8c1d05020dc471c8eb3119e26f44e493f7138a022401d803f077204d429689b909fa07dc3208b5ca7ef1bd4769452d8f3a14b2735c4c31cd54fd643a8b6ca7e7142c8c353f184be102493053ef879e0422932d24326120b34336856f24ca101a155c2ab002d4fb602b8d4aa7d70de46594f3b89ae3cea9f4c1210c9d31a67428c68a1071cf48414bf990b202dc3b188570e121e8c5fc53e590960d9c7d68610a7c3224445088cb1112130480c4d15836206b468a857101ad064e0c98197026d4efe51c8a4f1416298a9d1c02123a94e863eb93e4a6cb0bfc0d68080a6932a9c3688ab0a66b1a245bb52ed8bce4aa627d8550a2cf1d744df875b22ce1f1a70fcc4d09ae1bfc70f8e6488271d74711875b1c6a13ec27880a508264752932d00908ee005a902c6270c4604048ad4b7b82062dea8ecc20518b947563e187c70b7e15ca6c7cd8f103147161ff847708ea005a8c1c0a501421bca8bdc11302222b9a88dc92109d1443655387f71549006e00d8a8c9fb33f64552510794ea1a0c54050eda4d2026a86cc1010c593ef626f87569f0303e406b4f61814a4762786c42705e23af25f7cbef19e34d245584bef99e22a3450489d10dea190c7b0810f17de01247c08865035221a478681c5244247827c0d27915893d8666e8a8c99e33d845538ac507a629046b79349156208343218cf102ae05649ba8a57021e0364235899b077618e4204884b07053d866358a8c9e571c3400b89a304f634e2716c4611c5920269e488a910123caa7a2cf1f180d2dee1cc826116f60e5a753c0ef00123a9a796c7831ed93c8e28a8a709dc34e9c88385690d5e19e4067817c9d0b335c2268cd704c20e6c66b82610c421d8a038c07f00e13a0634788a09adb1ff47a249938656264a600c6df15792d5e60085f096ab2a6454187831f79254651080e9152520e61138a488dbf213c18a923a8c373c7c31445cb8bfe1b7c089863889b70f6c95443158636254418a92ed243e35b442784db0eee02a43d28bfd21da3cb49e48f5f2745136e18a92ed1ada186c2e585ed0636254490f884f09b63cb4142915116aa2ff49d1846320c6219c24687f310712d5626d9151109e0a1418a92ed1ada186c2e585ed0636254490f8425219a214c8e2867d0d1e065432090ed091e0cbc41f87f310ca1db4366850b0ce235dc2a344db8c36172c18d895109b60f0c740911a8c370c6c4a88fef27c232dc873916f21b1136e18d89511fde487c5aa93e10c361dec55b8a01246a1f6468e8cf7118e118c26d889d21b23a4447485a7240a2e7226dc31525da35b418d895127c22d5430d877b156e1f644e48a011fde33dc9d285cb0bda1b344278425219a214c8e2867d0d1e190439690ed16ae136c942461b85020c6c4a88fef243e4f846b6881d25d22ff474284630c36436488d806700b610940f591829d0b0c6c4a88fef16aa4f846b6881d24ca432c177888721b223d483189cc8c370f541408e850c360c6c4a8921f17fa3fbc18a92ed27c235b42318d7521b245bc2e54edb8d32214a742c31b12a2487c5fe92e91fde2d549f08d6d103a10846048fc526ee118c86c88a900ce45ea740c31525da0c6c4a88d6d07620edc30d8d7580a611542f686471aa6154426780f51f4e05525acc67d0e59136e18a92ed1ada17b4029855109de13e41ea84db020203dc040827906aa284a26dcd6d062a4bb46a985ed1a9a082404091ef25e2170c40d4315909e0c54291923b247a0c6c4a8921f16aa4f8428a8e6f109a3a54719924d18c2490449a8cdb0f7634a457280c711fa22142ae84db09991c9e2318e84862b148c427923b247a0c6c4a8921f16aa35b440e85150c02180c71992e917ce1dc418a9235279e336c3f393bf13de239445691e1084a2264429804d07863b8238cc1eb03322fc22d7c3cf1f3d0c6e427923b0e4e2d642d78d7522361c6418d85cb25da4f8491a902d0db6436434c8d351ec6214c30d926b032e35c465591c496b3487c38c923d17ce4bb2393c719247a4bb490f93cf0e3248f418d85cb25da32bc393921f25d22d545ac871925da372676d88689aeb487c38c923d0636172c97692e916aa35d46e48e81195e21a476d8b589d031c6491e884f0636172c9768d75205a1f446e48a05243e4ba423d8b551ada1b4436d90ed16b202a434c81ed1ec6214c38381970b923a043f9883f06b23cb41428bf09d034ba45b288669b93487c9e74d758e3248f418d85cb25da1c9e55b87d91402487c5aa93e1279e)) (q (ReplayFast.packedGroup 6 0x14b420b88530b1a0bc40548c4b0c1235844d28a2113ae1a3c80888a104862c9a6b0c0db05e2105c429858d0eee00ac2968365077a34bc7718f0100b2376c76c92e89897036c178841710a61634015852d109e0d947e483bd140634bc4de8a931bb63c02615c5e510ee036c11b841710a619f46aa883b06ae20442e286df03fe30ac3b2808109f6355a615c5e510ee35543b2835709fe44cc0ff8080929317942e2883a918b053c0a986471add0e1e32c8ee2824f0d6438684b9040a2e7c00b80572255036e1b281270a5a2bb420b88530b1a0e1c01480db0e9206644628b2f2021241e1b2884d00b21edc95b48c586ca105c1c38853033233041738f1d07e6070405f88c50d1244dc0b288c9120e252422f8d6092930d9420b838710a6066417383f3017e3c740e088c50d1205945c991370d2618243ec82e101b62524660852d109e0dc41dd8c1902321e846158a23144e3f2450d923f216a312c00b4c2b88ba38cc9e389b5185538ce34989c518573a5478d48c586ca105c1c382e707e602fc0ad8f1d038211743ec80db10a606644a480d91982213c1b88c2b077630641de811901de22d446281650ca22d047198a1f14e64f1c2994ea790ee4eea719c7a107c21d743ad825309ee035c7d380431446289c50d912510ee44e2615c365082e0e1c17383f3017e3c74429819919822a7422f8c2b01de22dc4828d6180b20f22615c94901b6326c1b28f1d08be29fc2328417070e0b9c1f980bf02b6070409380d919820ec429681210772015c52191b30f42094c3ad912b09ee21343a1874115ce035c2ce8043002d049e06d8365082e0e1c42981990cfa16344a480d919822bb4296860b0186049c1738f1d07e6070432c81651192231445c893901de1a8409083bd0dea2a7455480a91d822b6432741278186182c3a481990cfa163406c80290762224480888bb0f5e03bc09083bd076a0ee454e8a7f14860d643d0862b0c4e13f402b912b27b221dc32740db86ca105c1c38853033216340148cc10a5a036c30580c3185603bc1de812713aa2aec3f38e0907de376c71986511ac138ce65b8ee29c132244465867d02b61964771816515521bd40da86751f521bc2615c41710a616342968365116a22ec462889105ce3c741f984670cb2059206dc365082e0e1c42981990b1a00a4660852d109a30ac1de80db13aa3efc55d4c2b86ca213436f87af082e0e1c42981990b1a00a4576852d1856272480882e71e3a0fcc05f87430e82223444788cb117623c4834904101dd30ae20b885303321634014852d06ca1f9c7508891114a232c45d88f11d4e0b043448e3292930d9420b838700523304576852d158a274442983bd0b1a06644a486df15723dcc3d78891114a227445d88f11d4e182c0718fc292932bb420b8cc1158a0ef45148c1914fa0d941c3884f10a619f41f0837126ea03641d88eb3027e2a6c106860b185625246a64c2b882e2bb470480a90eb62a349698c0d082e214c33e8c2a9d67189c3228643166b48ac5f74aed8a5a105c1b288530f961f8c2c68aed0c1240bc3478b3519820e1c01488871122229445d88f11d4e0ef44ea8fe91e3641b259ad02f082e20743e587e310a61634296868f005622944788b350cb2237c1b2884d14163aca817caed0c12105c429858d0fc614b41b890b123ce00ac817828107763b4c79a92df8dea3b8a817d0b123ce1f6c20b88530fc61f2c81750b187c20dc440e87db082e214c33e8aed0c1216343f187cb0a5a0d944ca8aa915764b2c0a880a90eba2b7411b8ec1070e066444888a51dc622ec47886f527d23a9a576c52d268a265440e8a9d0a1223a4462905b15da105c429836514164b7c8588386a68b2bb440e87db0fc6105c3e5885323ce282c817d2df031e3fac59a821d205e23b296fc02b0fb6105c429858d0fc61f2c29683651122229476c88cb11be23c44268249166a033410e936e9c67416c20b885306ca182c071884d02ca070471951e7882e214c2c687e30f9614b41b28cc1070e0ef401481991122229446588bb11e23a9c858c60b01c62134719906988ca119c11593449c674adc5e88e3304552bb620b881d10a616343f187cb0a5a0d9432890410d1e2bb44be89bd1122229445088bb11e2282c5938cc1070e0ef47534b27882e214c347858d0a5a0d948588b2685cb0b9495b4e09954e410454d4b35882e0d941f78feb061e0b92593ced91099275e296841710a61a3c8349368807318243ec84170fa2214c33e858d0dea14b41b28b35164e0e0c79a91e71dc603649b484d71c12189c46e864320d2001c01c89a513ae0922834c58d0a5a105c1b2906921622132834c7470fb241a2573c9d5132a2b9a967c7a11a110aee4ca89d50a5a4adc5e882bb02ba4b7a8d9c7a106b20f4415a50699c121edc83450b18cb2385c10e8feaa0d337341f94fc39f8621327b9c7e70fc62ae276cc2f123663aca719c08d02c931ee604845f17a2063c2c6836501be213437a86590d4130b61248eb30fb62744616452d941a105c1b28c7b01b20e0c1de89dd076e27b402f805b010a021c02e80830a5a44b41c3823d046e0ec441289e11db227d44ce895d10a61f4418a87db0e9a19f4504884d06b238cc4fc86591c2e23b41604e33819e02a407b8279055d31ee02f805b010a021c02e80830a5a44b476c89f5082e) (ReplayFast.packedGroup 6 0x2ac05680b1052e16c4439887113da27f47e284091a5516c614085b113fa41f44f4891913f21b4494d45b19f56455c4fc89e90bfe34a43b48dc08a5b10847e2451389de188a20bcc4304c50e1e05580ad078a04da19fc409088e0b967e289ec85771d7415d91050eb6388c209859125a6335c57c42bb9e7a495a11cc2f919a9059e2048fc513da111c3ed8a1082cb219c43281c90dca05945728e8d13f1059674689c082bf122c19f4127a53a3d4a06dcfa701ad033e1028721019b449492440b987b20bf2046c133037204da045c0a915b102263208b9a80b302048998b9880731904811400780720a04044905b000d00e602c84170072214c1b8907d1b42037c0af83868113016420b803910a6036c1b283e10502001c34c818f1e6a1a3c1f78feb077a0edc53a821d143629cc4da8a770c86033c09391fa800f00e420b88530b1a036c178802b0a5a0d944488ed911962134044846708be26d411c80070012422a044c41710a6036c95b8bd1043a196400340598072105c429858d01b60bc40158aed0a5a0d944ea8a7f08be4adc5e8821d031e2294448889d129624fc02c884d0cb2386c003828118f50166178874d0f6e1faa01ccaed000a275404580db005614b420b885305e2163401c8059256e08740448281048640443db80db0056105c429858d05e214b444e836506e2275c4268ed31c364b7a044c41710a6163406d82f1005614b445089d506ca3b6459380071099016606d802b082e214c2c682f10a5a022c00280391122242445d812108f60d9402c8ed907920e0c426860b177100e65768ac5082e213c1b2837107c2061c34c818f1e6a2acc1f783b110ee083422e9202800b022c06d823715da105c1b2837110a60bc42c680b9000a1a64347818f1e6a057c1f78feb0762046422e821d06b23a9c4e28aa101520ad457d8049150e4bfc0678aad04921d9446f84d7124a4132002c41710a6163406d82f1005614b41b288911142229446588dd11e200e406f82811db221340028239000e002410e83ed07e6119c0b2400781b60bc420b88530b1a14b401588a511e2228446e889111960d9412487d1058203340b2808d03820b92002c0050112001c4e2824916821f449b9403981b600ac20b88530b1a0bc429688911196227405c808b06ca0dc437a8877041a057c76c8039109a04640b3845d256e2f4410e80cd0cb23b8c0b280891c3502e620b88530b1a022c06d802b15da14b41b289d1141608e405c82bb0c12416c76c8305a4ba213215dcaed15622a9c4e8841710a6163406d82f1005614b41b28a9b1dc6190c0c78feb043a033c55c812795ba399a067c2f100561f443a682c1109a23c43018601111d02e65768a0b13a208e420b88530b1a036c178802b0a5a0d9469a88a1113a237405c823d185902e6553823701722ae2045c0db00562bb4296841706ca022c56289d11452282c4298239077a280c6978be505e2163444888a105763b8a045c4170116049c06f8281019e0c145a089c504710c1620b884f10a614cc30480df0502163406d82f1005614b41b28a2115420ef46978be51122228415dc2bb119623743e885b0819f022c09380df082e214c06d82370ca202a406787490eca135c28983051696015c8d9430581be0a0420b88530b1a036c178802b0a5a0d9454a8a1f060a34d41de8be526d2224446e88cb0b630924698908a819f194409384170116214c06d86df0f5e033c9078755060a144e3498bc714450c1620b8a1f077a2f9415d40cf8c12022c20b88530cfa1b7c06787af024e037c054865106b2163406d82f1005608dc296836507a20abc13c80bb057626945118a251a6a08f43a688a12152222215dc41710a6163406d82f100562bb42968365077a34bc44888a51dc6404446588f1047a0b046988164824f213c045841710a6163433e80db05e200ac11b852d06ca367455980a91cea34d454e88a511e2049c5218ed906b221341e882b5055e015c13c8b4b157648ec11e87d1019e0b0405d8e08824f0dc41408ed28117036c0458305024e08dc121875d1575049e182808b0576290c43b83d1024d0c1604582bb0dea105c429815f060a0e1e79a8038860b21dc1b883b1024e046201cc3650a5a036c015841710a6163476c884d05e2229447886f50706182c77182390cb2001c4de80390581057e06d82f1082e214c2c6802b15da14b41b2882500b20eec5e883831e6a4044483860b070d022e37a80db00562bb4296841706ca057c429858d05e2022c412805907763cd43d990108117022c4d282390152288211cc0db05e2105c429858d005614b45938e808117036c178841710a61634015852d06ca0ef45018d2f1ac23b8c450808b164d057e06d802b0a5a105c1b289d5145602a4554815f14861e8455d8245047a381c39b884d0fca385c6e688ed0fa20b020afc0db01522aa4296841706ca090c1dc8abb1a5e2f943cf8c2b151e161c2c0815f0a261b8440685b082bf036c0548365082e090c55d8aa90a5a0ee46978be518561f5c11f802b13aa08e4703888911da0b040af88850f3e2a3c02587771e3627bc57392b7060a0a5a615c9d50056381c75842bb90ee179461586f5189627542ce80a301b600ac576852d082e214c2c682f101522aa43478ddb05762b048089125048621041ac8a429897167406d802b15da))) (q (q (ReplayFast.packedGroup 6 0xec0028710972b001401d903a96a30014925440d80761032593c0050076436a284c0050a112c7e002936895cf00149824ae58076370a56ec0051c190cd601d800506692b4e002803b199102ce002803b0165276e00289da88570014215489f800a00ec44f45f5807600142fa4acb80762c7a1fec03b000a0ff2509c00500764e92508c00500764782506c005007645ca504c03b000a3732502c00500763c92500c005007638924ffc005229d27f6002803b228527e601d913a93eb001401d908093e700ec0028da493e300ec70b49ef800a27fa4f6c00500763ee24f4c03b204d01d601d800500e91d8601d87608ba700142e949e5800a3d1a4f0c00513e527760028e9093af00ec73649d58076386a4e8c03b1cfd2726002803b1729271601d80051cad2706002803b1cc126f601d80051e3526e6002803b1bb526d60028ee2934b00ec0028db6933f00ec4cf49a1807600146d345cd807617324cec03b1e25003e01d800e911b00ec446488580762212444c03b1111220e01d888292bb00ec0028ae4915b00ec00288ac9153001401d88a892ab00ec0028bd2914700ec00288a2812700ec00280929123001444848a5800a2292036c00500d9228600288a0910f0014443489d800a22724a2c00513dd202e002803b1015250e3c48be6927f171437949258076322a48cd1eb1c1628f2483c647252d23b689989432269223e7328a60904b03d41cb47b7863225523d9c03b035232bc9d5452d800a2e0c29647a998822a7a2d8c319096114b67f8914e89db0834891434b8bda4ee219fc23322f90b9612f933c831b1f0c16a8aca807f2d2c12e8cd6807b001434188530cbe19841798581031a404201dc2e5007600fc01e89c50daa18f201ec9d5007600fc01e89b9067e461c4de403d807a00ec01f87850ee2211c3dd433f93aa00f401f8f75199a2722172c9c10bfe39ba14bc17301ad04d63bb875b1599033616a82cd02ee05b42b380808163028c8e240ada0921f02055c69b1b6100160028a0c8133179400b408b8d723eba043ce850c5613fc79f839a810b0d641ee8a128107100402fc17101010176321919502023b72002c297000a27b405889e5026a3f1420589e90a5a28448ab8eea800b3bac00280b113ca04d405580ad00ba27741a5813701b203a471c89f480bb001404589e10696016e10683d10c8e1e8c5c480531a9a427408d92ed010206b40d78099002e17846cd8544800b017402f8083010a021c02d912d190e27f4002845d0ef62d1c504808b13c22e7c3d4400580ba017c0418085010e016c896808b13c20f4405889e5019a28443ed800510ee2822066c0b113ca04d414b808b13c202ac05693c713ba04dc0748c0513e9001602e805f01060214043805b225a022c4f087db000a28244f48359096612e48b182050bd6033418a416789ae32b2058c08b13c20f340b380b11dd5059e77589dd0116278409a80ab015a059c5008b4d01b204da0b3c9dd011627841e68135015602b409b80d9072e04d404589e1079a10240b38a09067e0b9209ac1351dd50e1e12f8768869727c43c287a8826b0ec409a89dd077a0f0c4f289ed070e0cfc504878119690cfe1c3808b13c20cfc508834b063721dc1ac886708ba2f749e98205224a0c6c256c7a118050d2e43b808b13c20d641c3886708ba0d2c9e94387811627843f987f91412210c4f88785011627843fc8a090fe6210c3d4433f8ed2096c8fb4135826a0a5e50487811d3904d61d880b113ca0edc4f6808b13c2021c042808300be016c02e835910ee4f1c17e845d08d61c3420489e91aaa0d943d080a9225a27e439b8dc107de197443440b18116278405780b1026a28045af87770f5102c604589e1015e02c406c89f50bee0a5c30a84d7188219f419f87a50b610cfe02e805f01060214043805b011627843238053067e44b46ba85511412179c3ed8af914210cfe3d18ad2852f022c4f087771aea1e0450440b193ea022c4f08087010a020c02f805b00ba2d3489681350162491a09ac9f513e21e4425640b184b60944323805313420554040810f1f4e179c27693f30a9102be081904b04b64652045c0ad0162022c5a889fc8117283404583c513ba1e1c1e089ed131e28443d48647041a04d450490230cfa21dc1d880af08ba315c25a4135941a1e1c74e40af941a1e1c2d88a0d01160f144ee83c113da1e1c43b87a910d21b34863408b811627b43d9833f142228343c38fc5082227a429689e5026a02b4057848d10c611744018a0501560a5c3b58e651a5227d477089f881171edc4ee8a0d0f0e39ec11b838701b2022c1e58398811728343c380af01560a5c09a876b0f6e277469489f9070e1ea414089e51f3203a404589f48f6f28343d987870f6e21a436680ad015e12344f686d5104a27f23dbc0af015628343c387b3067e284414b81350ed609b473d823708ba218c3db89ed07a632241d74135941a1e1c3d9833f142239ec11b88650d9a30e44fe813513ba1edc4f6882590ee431c3d447b79f8a14b420489e5079e0e5209ac05d00be28343c387b316ea219405780ab052e09bc40e899d015a25741c38135017a18d4441876d126a251439b87ea8f6728343c385b19d3a282219fc5b113ca0cfc0558a0d0f0e39ec11b80ad072a0e6c1e780d9026e27723b4c44724a516c65068787015e) (ReplayFast.packedGroup 6 0x4bc400b4fc5a2ba217c9d8875c8d0f1554343865e9f870f2c2f585e50e1a4f4a7dfc35924653ee643b92ce9f670da40b14fada7922fec4544fab89ba2f4a7baca5501d2289a7b9c6dd0e6e27b48158bfd217e197c28b8e7a97930b4c5e441af835e1cd27a7c2030236055a45dc6dd171a2db43308b9302c522360ae80ed111a22ea759ceb309d1249650489249b4f1b4443481a9196e19840e08b6499e3056c8dd4ca5817e062c0b14be381d20eaa48bc41b1371069e0d382168b6f245c2ca85b6974705dc2004b9589ca1a1c6264b6da79206a44ae4ad784f212423e2c7c503e922ae2d188a927891f1645188d28d8b175c13fc06d126d08be117827e89a313443ad454d8fc2221a251c8a90fc6227224bc1a326ad120e07180eb1b4d0e3e78787c4842316cc8f7407380e6111c42f8cd704220bdc3b44301a5162a1a108c073088e217c66b86c527ea30148c083011f9e1f0c3e38d670b7e084400b88ab063e0e3c2584301980a1f0c3e38ba315ad01ce9fa8c0500e610dc5f1830115662b145478aa90da24df4631430180e610dc9fa8c050906335c16683011c52219c22e83fe860330149fa8f7519e201cc21b8be3090619f466b82e1092e0b342a68a851442260425185d50ff242e44138b95065e2a8c1808f4f04ba1eb22a6cca51f55125e4c88a8d156228a49a48aa71ee6380485c8bfb0a9a203c6d24483980a4fd490b8073a7ea3014241807314a23a2c6418a4e80e730149fa8cf109063ee40398991151a2ac4514934914d62a9c5b38cb7077a1534700836513720b848a58cd7092e2ae2039c0730e923eb2039d3f516da3dd46028cf109063ee423d8fb31f563efc76980570f4e01cc42f867d19ae0d4c1e882b304da329471491f315593efe6508a649f732acc5628ca11551120e358848310bd3ece5508a85149e298c2ea87f9141621945a386db0db21194454936d104e23cc0af448396da21545a78c050905128e21b921717c619f45508a85144217547e940738892129c25180729f5732845434cf1a7ea30146788fab1f5b31d49fa8c051b3e484c0548f4e9f574fd485e8fa992a631d27ccc1c516c9125e5b68c051e9e217c3d6844b092e128c5a784ff0ec6388c129829f0ace18ac07b857f075d3dd660287771e9e1e327b9cab119062a9a09dc10102753d3e9fa875d0eb613fc27b8b4f26be475442f82f719ad3d1e7458e8c9e7b21241b383690eae003c9a64f1d8d86335c35882cb27453bee1dd8f1c82770f7409d44db80a60f6c77d84da86870d0c79ac8a511ed3c9646088ac9e3b090c1c241d5839a07540ab4b5d88420e2475e80d90eae135c5ae486f80a60f54148801704f62d6404084f90aa2165c31145dd82362b7a148c05307aa1774040829109de2d6413c8fa710dd2d6615882fb0565177627c85dd0aa12ca66cd820f0de2074c0ab496787aa3532399ccdb219a17dc5c68c0917a21184594413d952633fc08785ed0c8e1ccc5518c4f0c761e7c366850b0a8e153c26b813d16b21842399ccff021e2aa45498981230e142c4b386390d9a4d4453a873310e22aac3f38cdb219a2392399c5ed0c8e1ccc395813d0cfa4e646bac4d71899355e3d28d7487c729d41ec8aab14ea083454991ed07c62a142718c4d19fe19f430a80d9118a043c08d8639002e1b342f28d5687c729d41068a9317da191c8118cff0d9a19f45b990df1faa21a40d4885307c62d9278dd2490bca17ac8ec8016816301fc1ab82cd27464a5200ec397072a33ac20280b10212068400e818101e93c4e4548b0a93fb27f44ae4f019152382a775d30711593b8e65684ff013d3b860cc93e29db32d3c7f34ec1a242026a759c06d1251077e0ef8f4e9cf739ec2ad44799ace11e26d1c8a51b4500fe3d1803e9d6309448294ea787b6477274ec6bb177d3a4604d8626881b10344ae430190be0c0466b4e818d8613e49c74e7f8d76217a73dc8fd12b92d2e12e8b4a962f2c5c92a4e7782222512737c2791a7139b6082918f0101399e8d887629cc313fc2cd47f180da1fc272bc6450c5938e6527909514c52f6605283d10e1a2f6267dc25f079a33ec8474e3390062632712c25108a5386e84683229a2b05ec0508f17080243cc68a845a813b02745604e1782f6100478b85690c6234540404e0d82fa19e2412c2ff04aa0f3c4124e0b8fb21f5c44e49f18cce198c4f886851141382612c8e769c0b1f9c866889c92e725cc6b88103205245026edcceb0f85373644488ac9b87159c3e04db7981a2a121c6c391071a0ad26d8c88d1195369e441889c96a32c8c1788b509b4b22a444e4d9da2c612ca002c0051db135b600290108077001401d93e49ac300ec00293e08a6300ec00285308b0b00142c243ab807600141d54d2b807600148bd4cc9800a4e82580c03b000a2c02404c03b000a202265ac00500763eca645c03b000a35b2594c00500762ca2642c03b000a3212199c00500760cca643c00526e131ee002803b23c52d9601d800516c92396002803b11c9312e01d800527590d1e01d83469617001458543df800a0f7a4d5c005007626aa616c00500763ac23a2c03b000a1d12615c0050076426a5eec03b000a43a2579c03b000a2bca5e9c005007638125e8c00500764dda5e3c00500764c625dcc03b000a3eb24bfc005007625fa5cdc005266d006600280188e23)) (q (ReplayFast.packedGroup 6 0x355c54284e30f223134772869b21061cdc5a8460d84be2d3406c81679c4e1d8a0a3c609039a05941d8860d028e2a8c12f839901b233fc0b38614828f05940e6860d07622aa40a38a21078629d4218846b0fb62a9c43b8bde828f04840b281cd0c1a0a0430486f507622aa44c08cff0fb62a9c6ab8a8509c61e446268ee50d361f9c44381468c1b2aa451c83c5078228847f58a74839b05945548aa1039a28e41e283c10c1a269c5498d9f2601269e5518a7514422a844c08d712302298c8be85791b3e32bc3f38d3103522692306caa9039a28e41e08a75078a288455081650c1a10248be906b1526040c27f82dc921328e43c38aa88c1b059455481cd14720f145108aa10762213c1cb85af01b240c454941cd82ca1834551825f039a213c29989a68c1b2aa43bd87db0fca1f9c55081cd15262aa4427853302ca0ec44c08853081218343a584e3205a2ff49bd88ab27522392306c6110c320364722860c839b059455481cd154e242451083c3125729d43ed8ee3154524260b282e51ffd07360b28aa912562a141d88b5315461e4439b81cd14ea0f0c51081031f3e412c20482370eae135c16ed01f0c5507360e6847b02ca2d4c5518aa10fca0a041b88981024235c41e38a6312123d8c3f38890839b0ec40b2892b150a2aa45a98aa30f223bb4531843108d60b7457581cd1e6124ae0b28aa90e9a28841e18a7517022a8c4958aa70ef63bb4531843108d610047c5cc3705b93bb65508aa913022f967b187e712ff34c44b7c73717fa2392495c16517023ffa3a6c04509b7191426d8af482cb2aa452783b707760ef451c8a2102ca1d3453a8a4f1256191409d85dd12de2a9c43787a31ffd21be322813b0bba21ba4b7c6450f4a3f222eec2010bb924ae5508a85000e367c5c88cb719ba06a47cc474d95520ef451083bb14720edc53a800714c611ac9e38aa70f021d3454285151fd21fe463a886717ce1dcc37387430ea70c4c775474d95520edc53a83bb14720ef4510800714c611ac9e38aa700b63ffa1bec7f9154d0596549837d15520edc53a83bb14720ef4510874d154e260485587e30fc2221c3c087db154631d43fc816500b642dc63f474da78e11ac3a3c00714c50bf61ac82fc86fb2a4c427853310a60df462042cf86e230241318a7506b221dc1678c5d24ed13260cb842a81cb036407280eb144210b454944ab87c20d360c8834c86ef23cc1a0419195520edc531836508160e0c23d811d0dce121c24492b5032227a405f8eec869b3854531424b894a12ac1ce421b85e2260444e892b0bee092c10d87d10ea61d3430a884d043e03044b7888284970bc445288df1ada092c10f874720e1086e4c082f10eaa22946b688df0496087c1a640e395261a7411b80e312a22884110861517ca2a9c26b897f04362a8c82f8a8481c70484549869d0d3626047eb82f10c2a09341bd80e3117e0ddc8388c2d09923e2c7324fd78d3a1a6c304860f07060d9c1b482f1049a227445f8883097e3b547c5c63b038e04521bcd05b130217dc62690d1188222841bc884d1cd63df63a188889d771dec5514d83971a43446d24d2587ba03cc0a74cab953e30245394c978d9a367c8a48d82941f1f1c3e18d670b7e283a634c1dd1d753196311862709f203ec0404bf3a6f639645b247b3a6f61eca043c0870c3e1d8a574c12b1421281e3c28c6e93bf1cdc5d48c611dd51e563468794933b189c311810109fe48c246eccaf0dfe214c4ce858713fd182e27f8c688a4b2e4c65244c595d24d62000c00b00023aca126c24d0d1a1a244be8886849b2604549869b110d009e554802714722a4c34e869b130221443f187db049a221c55188e3098a149452785fd84be1d8c26b8b4d01b233fc30a45258f020e0475e83671efa09d43b7424d95261a744c0869b0fc6228446e87db1552009c126800504920d9c8f4860b109913164108c8b0377121c0dd848e86ef2a4c34e869b13020014426422195522a4c07483bd0c260884428838884432aa454980e90c261a744c0869b0fc6228446e86150442003426f84bf098a09243cc8ca2844303a4309869d0d360ef43f188a11246237444388cf113a08841c18be5043e220a110c0e9077a184c34e869b192e18542108377109a3f5c110852509d116861de80e918ca43c41c483671106109c44e421b952603a455483bd011a184c30a84d90d3a325c84289810b42086c424822113be0e0c21388871142233c46e852584922fcc7c5919c84372a4c34e8c9715520ef44c0884d043e0ddc1b48883173502364c08a93155203a42d08aa3077a212c2fd85fd1a5e0e140468aa7195613845038c2d0f4228e2046ca9301d22aa41de884b070a1ed42138d2f0bfa17ec42389810f2e1f8465588871142222410d87710ede14940468c8a99572aa454980e90c2a186442887b48b43138c30a8cab0d3a14c2251c8f9066e108c23087c5091d009e1e0833d27ba0f0419e90110f321f840138d2509461f8c76f888710a2233c24781bb03ea408c49987610b420c4c72385d6a0470f0419e901109462192808c4252701128e3cc83c10fc20cf401384a3037621442474027804e00ac14c44a3862e1fec2514e47878a391a7f5c20d079e10c423584b510ee266a7f3c7e710ca20344dc886895db2bb45008a4e9fa7024c47b4eb58c8244cc75a4fc98522) (q (ReplayFast.packedGroup 6 0x7144a28770839b21dc0e68b4f0d7e17ac39884a5108107360e685eb10ee405476c88372651073643b81cc83ef0cfc0928a4f13023ec45768a630aee1f8c0fb4577827a061c214885320b606643ed8a9307122a8c11b87632226372a0fbcfb103ee04e4092898115da298c6c587c10f8615dc071885308120336200805f85a60b3406680170ac63f3402f40e393021f8444e88fb117a221c09e8125149e1bd433e8851136a18242d981a90d9a17dc11080e314420e04894854506ce220c08a8dd9150916ce23d895d08d22e5a2bbc2d3059a06d400b85631f9a017c8b241f7824a263c555898115da07dc531431b811a08820fbc7cb154a1f043e185b30b1e0b342bb91630102005c0b691ba82730494527831b155604e417d8aa70bca124c3a34139863607dc5538aab024a2604576813883ef07dc924431b86363fe443a845d169e125435f8b690e610c6e18d870c892711b46b4431b90ea177c5a7885883ef07dc249831a893f1f846d24493863a049452785e5106e005c80a846f0e8e2aaa19fc98f155507de0fb831b954e0bee22e8b4683ef124c24f8125149e11ac53181cd000e2aaa0e6d02510c104e62358a62824b04e455382fb1f8604941ac831b2491049617d813d0df204e45538fc30dea28e409981cd1526288402a86fd154633fc85f8b7321562c0c542879f03ee43ec06c8125212e461c8be850b25da13ec48341f788f624ac45488cd03ee04dc06c833f212d2c0e0258515134f1c44495c80f1dfa219a37ec2fb026607345108a390fce40ac549898119fe42fc8558d828df32aa437c878714711be609c8aa715522d4c75d43e386b20f5c259431b87ae0c6a1a1c7e5110d04e617d89810fb62d1c3fc8aa310ca07241a18a630dca14245498ee302710d0e17d843116c6425c7f58133060f04248dd42fb9b7a2aaa0e7c84f13022a8429988dc839b04cc67f813315260bec0e782fb039a04cc54983cb109e260433e8533041a3fac5318b7321be142455388771f86308c94084b485f704cc54981cd150a2604204843120de298c4298aa10cfa2dcc86f8509154e3f0c7228c22839b04cc67f81cd18ae04cc54981cd039f362430941cd82662a4c42789810cfa14cc7f584ed14c62a9c5b990df0a1104ce1e5847b1b2604e40998a21134e46045bd8b170812191437c413382722a841e58d931472073454281cf046e0bec8be8b170102425c5518ceb04aa0364099809a85f72aa409e8139154228e40e68a850f3a012c0e78237052a0bec4af8307024211ec4c0857906860f8c37cc8530cfa13fc79443e3865e0dc423d840905d6059421588870b3a34c44ae43438af20c1c4c08aa305da1f6c1a142fb83263b6a0e7c04b15521e7409e83cb13020e545eb839924aa102453180d90af2214c09b86fd0df2383c26b886910ca3d0456987631545073609c81cd24aa13e455083cb17ae298c7b192550af226046cf87631fce2a8a0e6c1cd212e10248be885309f230ba0e6c13915420e440e6926904b215e455187d1154a41dc550898119ea298c7b18d9f1fcd07361c8812102720f2c6c9809b039a2c5c1308233039e1c340b291972312028489083ae839f146c5c741cd89de04e40908aa304ca1f4417d8aa502ca146c680416587961c342588f31039e028411783ae82730f2c6c98a3902ca3e7c84b83951442015406c8237039a49a458b808101362a8c67582fb07c604cc54284ef0fb62a9c7e19249273204e49e9413395521e4c1e5813d009646643e8826d02662a921f1caa90f260f2c09e86410fa22a14552804b233209b4099c133021e0ebc386856d0f8d073611b8a210dea11ec09e8aa9130215e40e6864107c62a14025895f0266064c09b82eb037207dc44888d2839b1ae45b8823104b22a8c3e88aa50d72435c3114165879628e40b2917d0886102451081cd01b224ac0448a84925715e41f186f50c1204f44c0804b026e078c0458aa70fc6214c0ca89b487c71bd4304847b027a1904542804b026e04cc0898853032a1a8458181f6839b28842bc91330dea18241e5813d155226041cc82370c4e1904542804b12be214c1768ee113690596221913322fa0834081864318f218b427c8d6e827b213c55483b102ca073409e8a93028e29d41f18a39078a2884321897287c70f8c5538165039a04f4549814712550f8e0b281cd027a2a4c0a38a7507622aa443b824d14420f1451c8fc306b20f8a2fec09f0d723f0c12688771f5e1cac10285fd092a2dc413c811f075d2dc65b88e908bfb0d649f384b2849b0834321808b22fa46020a3caa907820f0c51c80af144104f6304816515520934551813d078a17f451c413d9442182467f813d150a2f7c0e6820d02ca051c531898116e6421485590df0a122a9c43b8fc31e0622a444e841910a619f43988e458d9a316209ec1cd17be0934551814714c618241d8898100b633fc5b990df027a2a9c284c9fb1152142209ec20d0c1213b409e867d18b62312126cbdf039a0594554824d078a1f6c5538fc314720d640e6887702ca0ec41f1c84106371fcc18d424d97be213c30481cd02ca2884126935d08f621dc1f1424d94422f7c23d860902ca0dc41408045078e33fc542890509c6313477287e704992f7e0a38a630c1207340b2837107622aa44c08a7507820f0c51c8a2119fe183455187db154e) (ReplayFast.packedGroup 6 0x49841cd8a3900aa041418a93990a161dc46308bfd05062f7423181e4862b13bc27c80e285f71d2436f4181862a2aa20a1c9810bee43346c1412585f606040418a7523064a049c586cd1c2a336c5e18a6303520d34140919b024a2a8c3cf8142824b2aa43668125010629d45e18cdb03520d343c38e1514c64e2c67b8aa51b1622a417d813d13021f943f38e0517ba2a4c212864110a619f41a98a4f04862d721a9c5131d210d364aa8941012623dc1a68a4f05f6060451c87a5024a04f40418a75155220743668981079a355c5108e1514c633ec55187e706823b34472434d94720bec0c08125027a020c53a8aa9103a1bd44c084210e662a4c18f815115450c7e42987e50fce1a841a0901085f7049409e8aa9010629d43668981150a336c0d48f0905f6293c2108db70f0a14545e188470c061dc44a2831ba0a23baa17dc6cd010629d466d928104832a145548f09130236dc66e87850a2a2f0c4238603021e1dc41368945075e0f3451c41259556020c53a81810d9a38540924221828e293a0c0cc11154d050e41e8717107d04e68e28497080d04968ab8a62819b020c53a8aa9076204f41e083b7155628e4527843d072a096c66a885e81630d3452740838162033404185c523062062046c6031099020e0588aa7024a04e455587db0fc22a8c12082fb0286020c046818122c602c455380cd0fe62d1c432885301622a9c5548125149e07243c0820d019a1fcc4c083d3133627bc02d8313216e1dca0c0c08d02722aac0a1808301622a9c3ed8aa30fc606045498125149e214c5848378830301fc03e86431db9023609c8aab0286020c09280b1154e1f6c55187cb154a09043f087e30dea260433e808d0c12190c4da8ea9030e038c03f8edc81c74b5c8ea408d82722aac0a18083041a049406680b1154e1fcc12082fb07c21f8c549869d10ce21940e48181011a458c258831f01c616e440c418182722aac0a183d301050236549869d019a1fcc4338865039203340588aa70fc604943e58aa504820f8407185b90b1e4bf2041caa9024a293c0588aa7027a1f2c55287db1546090417d87e10fc61bd44c08a21011a020c204916310a606045498a03109608820c0c60909fe26d43b18237072502360668125149e19f438e9021011a44cc1669309080616fc71a861a8287049452780cd01622a9c09c8aab0f962a943ed8aa304820bec3f087e3028619f418d9021011a44cc35e86b9059a4c2420191d50b7e38d40c092cd0ec60284102919718b9023651089811526254430985fb011a186482d8eb28637050c33e8125019a02c4553813915561f2c55287db1546090417d820d18ae12dc25a831f07ba3ff48cb93090b7e38d43b14143819a02c4553813915560bec0a18083041a1cbc39884b7096a191c2dc83dd0be201fc7fe40839552049452780b1154e1f2c55287db1546090417d87e10fc62604510808315262544110831b20b617ec3da806d10a224a427486188107049467a84ad06a613dc8ea82cd010512b627f83538c563c7c2004143824a03343f980b102722aac55387cb154a09045279163086a219c22e8353095a2a142d085c90b72163c2ca88270f8e4a9c19783fb002e081439784b903c2050c2bf8a210c560c6a2d0c139155604940588aa70fb62a8c1209163095a2a14527840910a61f843f1813d0dea2604398820d14420c6c30484ff136a1d8c11b8d3e895b02c45538125149e179c39592910c82288467f822086a702c4553833f8f022aa2120caa713022bb4531413990ea215c0928a4f0272083433e86bb095904e643a80b1024a04e483f93be827321d406687f302723354224835321aa12da09cc87501622a9c55480cd0fe63b6439885c90bce2a143cb83d1104e219c1978f9a81630cfc33e8241155604e45428b9f0bda21dc0928a4f000e298c2d084ad22660d5c21988450f3e02c436f45a182722a1406687f318be4d42256ca93144233fc605433f867e04e454285ed10ee4a441208aab173e28e406684ad0072415c102893e895b28840928a4f12a22aa45498125149e0eec06687f3130233fc5ba8c410b4a1a6c34e8111185a168219fc139150a2e7c4844241824a293c09c8a85173e28e42f68877048221849488409086e28846028a631d922a4a120c139150a2e7c51c85ed10ee19f435d8cd5152611241ab88450eee1e7c5518125149e090c55483bb0482302c9e68a20827304e4551873715521e447d280cc859f21dc6a18ed882732aa43c2813883ef0d64256413982722a9406687f318dd04e63a48877103a03343f98125149e26043d78dd3224a2aac10288650d9a001c531846f10621cc433e8853081210a42138d6d096e33d42bc882d06ae0b3c3ae40cd824a293c09c898f15560cfc0fb8aa5000e298c67a83ff019a1f020fbc1f7154e177c7dc8a39131e2aac0928a4f08f62aa400386f98f0e407439f8bfd1a3a33dc0e48b648bbf2a8c19f898f155604e40928a4f000e1f445318aa519ea0ffc8dd85b380be1f022bbcd3d01010cfe4c78aab03ee2a9c0928a4f067e17ac8b18746867f10240fb8aa7131e2aac09e8877024a293c37a8981107621043bb8359094a28e442980070cfa298c39891630d9a15e419f8aa304861f9c80283891a7e1d5c30789b4867f21a43bb89810f3e2a146db8cdd1e122f0c28a88470c06))))) (q (q (q (ReplayFast.packedGroup 6 0x135c06c80e512a24d5c88682f70eca406c56f8b730eee28e47ac89a08163086c527808314ea118c230884f00d603c405885f70dea260455187df0fba0a0c44389db117e25746098b09267100ee10d8a4f0106047453a846308c2213c03580f1016217dc37a898110be10248ae8579024a2a8c3ef828313b600ea092c0f1067e1d242bc8a4f1552020c53a80f1103a04943fc8b75062a0a0419e8f591dbe123c2e481e30e5a0c7c2918c6f0f5a459c552431f80d6020c53a8981150a191c5108c1b228a2b9218ac0f1147204e4542830989f60a4e3d1875a8437020c08e806b08ba10f442f867d19aa310406c86768163020c05840278106009c058c0cd0239009e0418a75004e2aac10d829319aa10fc22680b08527009c42b8aaa80773104584803b164d0a0e77280eb0eaa30aa10dc02710b22aaa013c06b010629d407886090436102421284230822108423e8a63149e009c03580f108ba31343e58c41154a036467a840107fe017c26b80f113021f6c3f08aa3110e2284491875b0ec61f043bb8ef7046e1fcc51c8293104e0a6418987610a52431210dc85301e201ac0418a750c12009a078c083154e0a0c55180f1027a01ac53a86f51552260410d8b530e66293a10dcaa701e2020c53a806b219a0a0c551813d15521bd44c08a390f0e3fbc2fb873321a22dcc66d8d8309460cdc8718b0304362a1414c879f025a43ea141c0f101062aa40358a75130243343f38b7319b62392078caab154e020c07891570239088662083310c2a162426f889d11120da472540f1954e2fac07841918faa1f4c44e40f1810629d45538869149e455c0c8406b952603c403540fda11a13fc3b183910c5503c60418a7515520edc110406b81e21fe4432886701e21fe41418aa901fa2a143cb8f59010629d4230881d05021eb4549806b1546260476f85d10ec224844a1851516ea211c424888509d61d743dd80bd193208dc51083850302293a141c0f1010629d45a384631552020c53a939701fa2a143cb81398ff23fa428a8be70ee61d0c77540f1954e01ac551808314ea2aa40788a3916a6293c2558a6322ae2aac07e8a850dea260409c8cdb140a11843c281e59d2a06f628a81479152421c5084139810629d4553806b154603c451c8b53149e2aa42558a6322ae2aac21080fd150a1bd44c08c09027216342308463028e2e6c4da86a11152438c178893d0b460e24491812d0f0a34da0a3c42100ce07ac1c98d2f183e0d9c47a88db049103c6553806b1546020c53a80fd150a2a4c0788a4f030228845ed8aab028e109438c88528303190c1e78b7a828f2aa407e8a850f3a2a9c0788a4f00d6020c53a8a930dea26040a388530812108c2d78a2100960604450806d124624dc7908d3683031e742c38f7a828f2aa407e8a85010629d437a89810b1a04e44da86a108c6438c19b82f1028d03c655480fd150a020c53a86f5130212ac531915715563024502858d08c2118c07889b50d4208fc8718337028f25044af88d703e903c62108aa90f3a2604808819923d20e24649884906d20a0c3a2877080d7051c0418a75155204f407e8a850f221f9c0358a630dea260439b87e5279e40b43ed80f10812214c09c89b508c606644ae88a911fe23cc18f8c55149e10e45498aa90dea020c53a81470fb604f407e8a850f2240b439b93cf130203c420488530272118c45488f312ba23fc18f87e70fca26d40c3867d109e116c9c18b03144103c60a387db154e2aa409e80fd150a1e448168737279e1f940418a750fce01ac531874903022a4c37a898101e2214c33e8139136a11742318187202233d420083ff12ba22a419782cd00be23fc4798081063e17ac140859b0f5613cc41f8177224903c63ed8aa9027a1e448168737279e1f943f38a931302109421088e511422294527846320c622e447b85af091a28841a0804b01e1051e555806b14c62aa407e8a850f22455c55387370ff22f9a035c0fd150a2aa40418a7515261bd44c084ab149e051c0f2806b081210445558309037a1fa45858aa68613020c66d8a74837b020c53a845f172e22a44fd8bdb154d01ae22f8b971c2a231c2448487037a0c2c45488cd11e607d4184806b05de2272035c30b00d620841a043098f222e5c19e8b0283cb020c53a84ab149e2a4c0a3845f01fa103c24481e303d6288432183cf015e35bc63c413985de432c2c689b481fb2a4c07e8aa703ca3f645518aa720f219045538aa3061244cc17d885f062a298c5df915d08820b5465d84f90f86283c2df862d046a0dfc40c90a704d604e48574315810637ac53a4309810629d403f87db15563b1c42f8af9087e02c217dc51318c907965498eb509fa020c53a8aa903ca28e41e087630c82020c53a823704c2293c7c88ed7155603645c241e58f462d2a07eca9301fa326c55140fd824a2a4c07e8aab027a2aa4041881d0c82148c53a86f513021dec39b82fb03ca214c3f387e50cfa26d4865819520220c245fe8463023a117c4568093124623dc60f831504860a0c527816906a6218c872431596ba1d5c273800b001a229c73541e58106049454980fd15562aa43bd873705f6148c53a89810812104421284230842298c52787e5113a01b449481e50eae139c005800d116239aa0f2c5af14422aa409280fd1556020c09e877b0e6e190453a8981046e) (ReplayFast.packedGroup 6 0x293c02f8aab024a009c072887d0fe60df4078c7c319361f0478791e480bf2aa40728a75003a293c1db837f004e2a848738cb71fde2574475805f0e6e03c43d78241085e0d9c11e822d22960b0a217caa901ca29d400e8a4f048226040138aa121ce3fbc02f8737199a02364f083690119090607887af1552017c3bd80271542039453a801d149e439c7f78cb7115a230442789810482219463a876b085e3bac22dc9ed1d9d10be3bd8737076e0d9c018823d22963c143ab84138b162b72207c77b0e6e0edc8a582ef048a0da44318757110a12fc5d640f19552017c3bd80271542039453a90e71fde32dc4ae88eb06fe2a9467b87d518660c34078405f804e2a8c6cf805e85bb09d4111800d1841017e00e837f14c621a44328cf718ea11743f98aa5154e43943e187c100be10048ae859100e3351c3d08070822b03a408a40478bb21bfc94986a4803b039453a80271542007451081f115520f0c4c090e7008e118416e8aab1742438c076c8a901da0bae6578f4d11390b76023845d06e20dfc5318e39170e090443287f319ee2a9487285b28483009c6cf4047804e2a840728a7521ce0074510837f10d2219c5cb8241008e2aaa120c0e514ea009c55081f115520f0c4c090470846123418580ed9d8a284a023c0e514ea009c55081f115520f0c1b8884f091a12241858c7b05d623cc4868931085e01a40cb819b0e0e208c87085d8803b0dfc53183cf003a43fc0238aab01da16bc08184ff08120b72076c0471556039453a8027154231b4549401d84820f3c1bf8a6301da10f42d7801c81db09040138aa115460f3c1bf8a6306e22aac07681030daa1f444e790e5154909061b880271542039453a840f04be2a8c02390e701da1d3436a886908ba0902076caab004e03b2023c3cf06fe298c21e83970b5e03645df867d008d103e1e7904b081e0e52076c53301da214a207c37f14c6009c204843d155614cc429440d9e7e47e45b542e388be27a42428b93110e0b8c7884403879e3cfc8fc91b686ff039453a80271b9e2a821bcc45f208638521a6c79905310cfe88d895c8677211c3a78614866b07a4058848881db04840138a9301ca29d44c08d91084610943f288a1117203b43088baf0c3103b609080271542039453a8423130210943f288a11172227442784df066a00240769030866b1f944ea8fd515e6184a18fc85f062b0ffc1668cd685ef0bc4725889d1b461cdc11e89d51099086e1b48888824b213c01380e514ea14cc604411d823a1b644ae411d90162192078caa50e7e009c55086d9154a200c4338e410f7a24d45bf8313098e156447e85d281cb039455580f11abe0492078c21b15461cdc0788a4f14c60d9408e8cff1099086e08e80e5155603c45278a6306ca2aa40138ed304362a143d18413154a0bdc3c08aa710e60d6424d8d1f27b233e41958b4f01022eec43042f790061cfc426876d0c5e33da10dc0f11552009c5318ed30502047423d8aa10a461e1410d8aa51c5e1e847818d31196e2a9c04987f90baa23dc7a4421b9552009c55087850e7e3b4c9e78803186624d468e8f031a620a044de8eeb0446143c47e8c20823b039455580271b3e31d46028aa681cb03c45278747004e2aa40788a4f1542260408e8d35196e039455187e50fce239444386db20c624cc43481c52149073e1898b64827b1f04787883e81cb009c08e8aa7027a2a4c64d8a85154232dc1f0847b01ca367c61c8cdd062e3e620a1c1a917e504f60e78027154203c45278693027a18244c08853084e050a0e7c02715421a4c867414399fe213430987430e82120a09ed3eb10a504ce218839b072e0f5c13240f1879604f4555837108f6009c55089811b3e039474a81cf18ea23740d4845d02662a9c34b8b5315462b4c5318b65086203c40da8f3117a904f64dd8125954e04760138d9f18e902f605e888481e310c4427802707b235c41cb8a930a66316a072c02717222a82071c7e711c903361db8067083e392c075838910960d9c1b486150c26138c26c81951106123c46c833d0491020e3fc884906ce0da49cb87450ed901ae3ef84e30a6218442c689da80770b3466a402781c6293c01d8aab01062a8c01385791e7e03940354083804e1f740784027819a009a03ac36d1111009e554806b010629d4078881d023a357455180e300762aac01386f513023fcc092867d19aa313462082e109be221c45088cf117204f451c833d091a3a5c06e812d00ea0a6209ec03b1556038c5278b4319a904960418a7500d603c40138ff300762aac0718a4f13022efc5318ff713f6336c20640cd810629d407880cd1bd6298a08ec0e3149e2aa403585f7010629d408e83c10c1a28e208ec0e3149e00ec555802700d6020c53a80f113023fdc7f98cdb066a121c20480e590be19f466a8c4d09ae463a071c03b1556009c554806b0bee020c53a80f113020edc7f980e501c61afc42f84091fee122424383350dce06e431c40e58af2038e0418a7501e212ac531803b155645740138f77154a217c3608cd501c60b34984856d238900ee0788027027a020c53a806b0676336c9cb8142804f009c078881d010600ec43d40b1838a0724627403b80d6020c53a80f1004e117440e860913021184231811d0436293c058803b0cfa1b0466a88550e461c746268c4116120b8478b917907fe)) (q (ReplayFast.packedGroup 6 0x427238cc3d71ce11c5e320939e8e0f1e94978434988da0d2237ec07f22991a7e3bb927c8cf7148c91e467392b22a72338d2ff156518f69878ab28be71a7c536431da2ee2b0214bd0891591094e5e08994842726bc4ca41d1959e2a7208ccad114b104360e88ee88153046452140a79b4229241de8a1b012e09ec3238053076202a41d7810f230e29cc0a88e5b014e1aec9cd91c9020213bc02c934f1f4d02a622e831d056602a437e4097842604341db809714e21e147b6880d042604341db809714e21e141de851519ba3034423860318c24f045734213821a0edc7b241ab8ce200720cfc6730039067653b87851eca33747b6819d179e1ff43fd81b9133d025e08683b71b423d9404b87a52721025e6d0810d076e0ef450d83b104a609ec04b810f023636fc7b2863d2721025e08683b71eca4e4404b810d1b42178c1db83bd1436014c7b283b101463a8c3228a730bee3994285854b09ae313430a867d092e03641ba801d029e2134109819f0e7e442453d409784a6368413d8097021a0edc7b293911b42094c13c810d076e3d9453b81ab0d4a001c14b847714b90a5e352800714ba345400e91070bfe214c487866084a704341db8da1077a286c1d885f325e219ec1d78253002e06ac23b86a5000e2972129c3b11b4204341db83bd143619ec2f9805316b20ac47b280a30bc63a8c322870704a629cc2fb86370a16152c26b84f109f6313430a8081092e036414b801c8e0f04341db83bd14360ec46d0867b00a6028c751864514e617cc2f182b1046e2d6453b8a790ef61cdc4fc89f50eae2a0400e84d7160e4f7c2a5467b8be64bc4087811b1b7e18f62f18f65189e1c5c3228a728be7014c5ac82b31eca469c83080a5215e043c627863d14e6142c32285f2821b29241e18a171ea219ec0868a4a8cf719ec52883b11ea233740878b448cf73d44136867b14961e149ce467b94920f0c50b8f51021b043463a8a5683ab19ec00e41ab876e0ef450d811b1eca29dc0da80a11b420ec40fd8a710356191453985f703aa29e439b89f5003a370452e929f0e3229ea0fdc7850a2a3dac767880d101e3c920eac60903a9076e13c83ae83ab1e8453b929f14f61d743ad825303aa3a0c6a384f509f616443f98e2f1c1a1c1a0eac7a10eba094c3ad811b261a07ec0ea8e2f0c92406c8ae8ce683ab13c40798d1283571e949788053035629dc5948f650e2e17242f18705002e078c08d81db03aa078238bc0530f4a15642a780a30a16322475141ab8f4a4bc40298f4f0bda354c43893d7002d04366d087a525e2014c1d8810d0e2e06ac7a785ed1aa621c49eb8f0683570ec46d0810d0e2e014c3d28a510daa2ca42e881ab14a64a7c52a871d149a1c8c2ac8551014620442778ea31b163e9a391c5c90bd2261c8ae8d0c8e3b18244fa8e651c3e0074285867d21862c8238bc6471ea21c5c67b8a548e2f1914526864714a23d446d087a525e20ec438b81ab14a627d400e8c4f021e1c6691f801708ee05ec70b93b30cf106ae02987a50eba1d6c119825309e245749868fa710be03cc0d5814e8e2f191c2e8cf511a31043652486a5021a191c32285d114a10436524810d148e1c6422f86fda0da00722e8cc6d1499043637e8a490d4a368402987a5076204345288b290daa31b461c8b91149a1fcc24087010ba222cc00e410d8dfa36843d292f100a60ec47a785ed1aa6043478391ef0a36170438b845d20da42ec00e47198dfa36843d292f100a60ec468c8f511e9e48fc78347178762362c7d3815501ee3dfa086c7f314921bf44338865118e3a3422e86cd148e00740868f070ade499465d8b0e8dfb1bf488887068dfb1a9437e910a8e0f3a3400e46fd94aa292435283c3142e368488886fd0e0e281c52547078152014c6a985ed0c8e3e0c2a886e90b76170c8f792430ce61cb40cf808109f61b7a37ed29f14a11b0664d8a4a8d4b296c56483b71501186e3c0876e8c1b020407c92c9135a09922fdcccd14cd17c65598ac9153a1a4c4ca921b0b722ddc53685f1003a41ac21185fb0af2227474a8607a1ce06a445445fb88f607f463b93a68be31a4c5bb8a6d10d2117474687f321ca214c29890368bbf00b4626897c8bb3197c33281c31fc9174652d868314a1163e16f858e8b7307bc38045b38bfe3aac33045038c562bd428145a185de27322c7c035156915663d292e68a7f1e9402986471f0514ce45487e702ba2272298c5b30f8514a6916863687470b4c23a83a28a272ad468b853e89d7184430980e7177112b606585570aaa2492255ca5d148e302453744a3a3b629e224dc9f10d02198a118c2312681125e539867f14ed12462e285b90e5909ae1358490891b43947db44858b8e005a23ecbfb16d907a60f48463091110be014802b07110dfe015823d1b5e181430388850da22d9c432880d16da26f452e437d99ae0bea120c7c70f8616fc8e2422d876e3f82092cadd0fda40d40f7894b08c61184749809281cb090c77d8381032e2c2a02fc62b09fe2be2013c887215900760728a75003a293c02f8aab18122aa40728a75003a293c1db805f155608b455281251546009c55089810d321a5c50287e721ce118444e8a13178622a2116c01d149e017c55580e514ea2aa40138aa1130204761db8c090d321a5c3ec8a05110e439c230811c824b009c5508c39003a) (q (ReplayFast.packedGroup 6 0x218466a870f0e1640941ab85c514131c3425b494997fe2d3a190cef5131e0c843cf87a1148648dc5478a0915810c8677a887712922b24190801706a221147e1870b14b21fc442ec00714d90c8643b86eb06420d2c4cd45358f3e2a821d2c87710c22b2453683a510ba1c321d2ca6d0a6a0e92549c8770bca16fc0ff8506874b21dc4308ac9074a005c42ec5e503fe2c5c42e43a590ee081425a83a503c114d653685351526005c0c185e503fd2a4e43b88611592081425a83cb10bb001c52c453590ee2174102816f0a69217643b80170bca07fc0408f971e6e30f40d547f19dea21dc235885d247648dc5498aa70fe246ec1ff8175154a02041ab82c51e36005c2e285bf03552a965528ac0954f2b048b18aa583ee290c1198aa394122a3a0fbc87703ed2a4e42e923b1526458c119899a86530d441948840864b0d44192884095273bd442e923b152611ac1ff8aa506b22a8a552c46b10ee12cc1e88aa3937e1d743cf899a954330345474a9388d621dc1e5843117ae12cc130825906a20b648004a858bca1ba439847f182f610023dcc6ab177d19968ab8ef48c2f1e8443b8359040a300c62e40bf817e185a1fac6cd0ce905762fc87f10d1605741fa87b90cc929d611991052309298e27891bf149f081c6924a398f422eca195c7a127b220f4195832507fd15d6335817d10be348c8ae42118f422ecc108817502fa13443ad88230b3206aa108c7a10cea075435b86b509a215d461e82110101133e037875d0ec605ec0be866d0f46133c96a80169443215c42c86b522b909ce39f8c3317fa09cc16e49a18af226847204a098f1231ba501c9810ce927c62c5861893df0ff468e49cd84be3a14930808723463cfa4acc6b712b126be0be801c935b182c20149a1856e45741ff499f8da223724cdc033151d261e2f492a893033c7c4b9c62b1c6e189a4acc6b50101254620283230461253e4ae88fd0e722c4c610800d098e24d45ce877f1dd52176439885c928321cc49fc85910ae1ad45a7493d8d2a4872499c1ab26420072495ce31197e3a7c33a49259c6216447aa8d770cea2be46cb81a31989248694f8ac0922f19145cc4911a1e635ec33a490d887a16ba2abc90d0aae197a487c5171cc924364268b3306d62822484c67d10aa2c423ced32f14821e7454649079cca2a7a46cc1f115cd201e39f904f100d201639f8805167d17ce3ad87630f4626fa08bc117002d071e1b883bd0be6001c51640a78b0e209a007c0971b4229241de8a1b001e029c0e38a710f4a014c48e86470bda3e0c2e1851b1b0247bc46c8907052244cc57b49079cca29ca46cca1b123a16ec2e185ed0c8e014c3d285510dba23ec04088d909f61dec53c48fb84121ab439648d99436029c49a87c114f5071e04b8da114920ef450d800f014e39f40e347fd8d56215a0e3c785103a1bd40e3884717fa31840a383458dce37220e3c785181a1eec28881c719c2051a004c77118c23bac0048ae6814f142c48e8f22801f003c5388515149239f41de800f14e229f43c080a7181a1eec37281c7068a2254026852f103e2f9c3b98743181e3baa1a2c8a90ffa31fa053c8471945003e52483bd1436368404b83b1001e029c32380531e9e005c46c84d711f60d1427e8a73230e36a430a48fb94fa211c42585ff06721a9c37484fd14f21f240d5856f14f523662f085510f460d1653c89b714f9003e04b8a49077a286c3238da114fa142c007891111b22bfc1a248d9801e13f453c84d714fa1cdc3c08a490eae0dcc426400f9b42025c52483bd1436142c28b864700a629f43c08a730bee003c39b87670e8629e43d18aff0a9e135c2e486110c2a4db42c68482801f29f419c8da1012e29241de8a1b0a1629cc2fb85170c8e0ec40298f4f0a4625d41b4836506ce0dd40078a5d0c26185449484d70b1213a42a487db0f92179c2f086a514f6457400b878385a647121a2cb491cb50ce68388a7281071e0c041433386720cca0afc15f0689000e1b380028bb3212c2ec45b98d3216e2467c6d5260122c623588b08de717e480145319b1614c2376c0af0e99194632886f28d93194436446c78ca21b1a00fc651003d15ce3288572830719440c146798ca21bb200ec679003919d633a801c917f4cc400e417d82fa00720b9c173003915ae2b5801c8d5f1abc00e46b38d66007235bc6b7003919b6336801c8cdf19bc00e416f82de0072335c66b003905d60ba801c82f705ec00e46b18d6200722b2c56500391ad635a801c8dd71bac00e46e98dd20072356c6ad00391aae355801c8d531aa400e46a78d4e00722b7c56f003915862b0801c8ae315c400e45698ad2007245ec81d15991e6e0148d6086671e6c199408f8d12023a1efc42f1735000e00183de917319c495245b79f8e16da459cdfb14d922c61e9899a8c4b213c31245fb8bf629b2066c419122d018603080cc8bfb0f5c2fe42918c8a0a4223cc32b08f1229e5aa8a9a90eb0f447954837a6a62b22416d26f15750166320805890471e84986405f9d0a017a343c5f90d0d20863ce8e4690170f145f847fb87b225ca241c02909051ed63cf8cfa8a8f241c2a347758eea34aa3b5c7f91e591d3e1e78d568e8f00b45dc474580fe477a399c02d15c910361e7840c8277191409d400580560012397c0a11ec111561e684548e4716444a7471d8f46) (ReplayFast.packedGroup 6 0x3a041c5856926152ee642d8b1d087a24ca5cdc3970c5613e479f4b998aca026a560ca7f07622b04020d06d08be29b421e8397072a010442f4ac195761ac45cc8b9b17d62b143dc89330f922b0442f85691e7d2e6e3588f291eaa2efc4994b998d62189c3158f55003a06ac42b81d90e26126455987c112412e3e44d887f22e92e1691b907a81170834321808a96f711ac10693bb0c8639740458357102e45925b5c4ed268e4eea5aec1c921b92d665aa8f1f003a19d42c891c696ab189c31587130b2206aa092ca8b14f62634557887f103a04924ecc9d90ec52d2e42583eb0cc12d165b386b1168a2d2c5a7886910ce1b340d5856906212d2e5b3886096933d543154b458d6243f259fc59124b12ca62b781aa964f008405289e305b12c866d58ab4835f020496083970c9a06ba25dc6a915a245f41ab80cf09750abe15682af0f4a015a588cfa301352c3e711893307392c1e2b487c6960714c45754aff95da362c0be4af390ee1aa48fa8a8509252bb62b887c095cb15a497e4adf960a0b3498484930cda49b2569c56f092527c634889f095570834552849301e610cc4d140f3841a2b44554856922c603cc0404aa9a54e005c37581aa954b15bc98488089547458c5d1494392861f02504c7c12226250e2b48080922747445d9849c90d710dc430c6b110bd1bfe4328c250dfd03ce0ba8f15036603cc2b8801c82df05bc33a481b80a61e8c2f086471a9a366c693480995a21fc62b7875f8dd206aa390c433086a3b72387c6db0db2218c413936d09163f4c0af470b8da21a0c3d946878ad206aa332c44b237d16fe0ba801c8aaf1ac490b45358d4e24ea1b1c371077602a2167c3bd14523054511412f8a2e220a04ecef502ba3ed45648ac1158a027416789c314da263c0978a7e859f3bd40ae92731f6a2b245608ac5013a263c53f8815059e1aac42f812f14da45743dc843f04fa244c547427d89f6179c2cd85650be6101c0bd817d002e1d7c13e8363065913468ae8400813b057404e84d124e63ed45648ef50a6a17842ab8e8d0d55155e536885f22ba13ec88b8e8d0ac114d60ae809d1dea3ed4564898f1f3913460ae8ac5151e244c56043a58cfa3fec355428b81221cfc2d585a7126a2e743de830d0446104422f8275077e0a2c243434f8f420d3c41e415d82ba1b3498d415d95823bd4086815d074a2df453f923709a2290c2ab85351539155e64d8aa28a6b347423184611592265429a8e0b1d2a22a229ad0cd1591134653f88c714da1e845d9853509a23a340d545359d1a12760be8674874b3bd491d8b7d02bb3bd40ae86ab021a29fc91b86dd10d6455c536415d9dea2b04086815d246e0e9224ac3cf21fd0e9656487d70fb2167453f8995074a27bc54e43a59d1a1a9a190c07f00f61b220aec321074a0574564867d021a29fc77a8ac1092a1aa45688c0910a62ddc52c840914da09844e184a1072a4fbc78b4495932a1b7442984251c1611c60d4880882bb1d2454e810d14fe207477a8ac1132a213c43886ab19aa41fc1708a6d0dba117c5f58a5906ca1a1c0ae43a586422a742fb867d1dea2b044ca923b1576366435587d30faa1b74332855714d90c8677a86a7059f48dc746410d9dea043454e82cf22660d5c35d923b0d4e17fc36e853524321c82167c10d153a0c8477a87f1059e1c2c238870d092a12742f287e9249248ec2df8e6107491c2e77a810d153a2f6c3858ef5059e081443b87f114da206c00b835109661c3c1e58a5890371c2c77a923b059e08140868a9d064221dc7c787f114da02943878a590796494c1f19097045e096476083ae8e172b0477a82cf0e7e043454e832110ee415c54784a51036492438585bf006606aa40dcac11dea1cfc2f2870a859f0c8477a88770fe22b0439882cf0bca48ec55288770e62179438685eb096e0d441d2410d86423bd443b8609021a206c43087310bca1c3425a83d315a921860868ef510ee206c430923b06421fc4536820b0c12250c52c8fc3162e08cc611494390ee2184387481b9dea263c40d472190ee21146aa87211411206e91d810d1dea2aa45478ac10e7e2aac40d87a114862b4c3f9894295a721dc79b803315a31aa43568080955721dc2f585e50e421c3425b83571556020240dc877108a20ec1a8881b15a22aae01986ac955348ec77a88770bda1e7c1a5884506a2206c5cf85ed0cfa170c6ba85468a9f153c2e18f82954f015c6a58080839b2e7c02b912b27b1043630483211dea21dc55385e515522524611873124764d4408684a5169e33e40e6931f0b7e166a554cef5154e2aa40d8923715a22aac5de923a95a3179443b8d5510760d641ab85c301021aa42cc86dd0a8e2b3e62c8a8e95571e843cf8a4312862a3a554c73f15812a9e5608aa58e7e1c2e55285f70e152a961908ef510ee2a745528aa7088e3f0c8be844324763ad435c84ff151e1cc4102862b00664a1c33a4aa7953a2a945368ef514b22a9c35d870e954f296454e8aa514da3bd45538ed90e1d2a9e5ed91f4954b3bd48b186b90fe11c3e0038ac88e1718241908ef50e1629642238fc322fa48ec387894990ee1cc461184a519291c3e43b86a90dba14d4601883b06a2206a385c3211dea370453691630e1628ac3f8867d18251c2e2f58877041a2fb43988a8f01aa1aa2190cef510ee0c8491d894910ee)))) (q (q (ReplayFast.packedGroup 6 0x309c42d856f003e2d6442f8f670d9a19d40d1923101021ddc3d682f905021f0c3f9881910ce0c0c9c381c90a6e04e453e453782722d0a248c3bf167a4a321dfc38b0d760efc3219190877f0e2c35d801f077e16b442f843f22ba110427f8edd0e4a18aa1c5c38b0c861aec00f842d0c4604047aa84911266182c42f845105f21b0a248c6bb0716190c3118f55085a12442d692050a6d16b61888e8c89231aec1c586430c46343c33386cd10be457427985ad1f6d11363f98e8c87171244226838b20da4e24694438b8d76007c430892508a20be442b86c30c56471c1c54925835a068c3158f550039216e49981ab0e26189a248c01f089a1aec42d8f1f20121c943118f55124a447400b84910f81249605192fc8e4b456435d87290e4a1c4c286485b803e11341df86bb10be1104315915b1eaa32ec42d89a901ad216e7aa92248a1b217c220915d1e3e187c2bf9009222e158c00b84ad88ee07821dfc6bb077e217a226c01f089a1434256444d90b6182c35d801f10ae1c4c22683ea90b7007c35d885f077e1436286885a91370edc007450d8dba3a347e08d290bfe06a472991cb1d321434750877515f9216e52a801314ad1fa648b915e8d873d543e346679eae06aa2d6c56916aa14de65d80f686fb189c42f81ad087e429c1be44ad8d76188c9cd8f1f125511360d58f1f16910fae33a892b238d0efe35d915d16b237d21c5cf1f0ce906261b68884803f062479f86c3077e007c13b8121087a0e2c52e8a7107d629dc7b28d3103f50e2e0c48f3f0d86007c13b8103071610f499e853703120fac21e844d20da216c227c45f14c9113600f83cf267a0fac0c48f3f0d8609dc081838b089e10f45c781830c56249449581ab195237dc6bd8ccf029e0ebc14e8d6e87d7226c00fc1891e7e1b0c1c5843d089a007c256897514f2286c53b8a5d1eca41b423384650bfe420c5c6895d006a323c088877513a2131c1f5884c895b007c22681891e7e15e421e906d121a15543d784ac87d70fac333401f889a062479f85ad09f21b0c21e8409003e18ac49985690fd22eee53d8bb9a53e29da3f4c7e91763117c5cdd37926451fa62448d1d186916b622681891e7e1b0c2bc843d0c9e2dc410c81830aaa1ebc2d68a71143629dc52e8f6520da11942ff8c8f171a3c243ba45ada0da2434256ce8d173616b469441838d860b1c0c18626889b0624227844d00b22fac0c48f3f0d860e2c2bc843d0fd212b430587af176229e45388a1b14fa29747f489fb0bfe3f0469490830a1a1dd25d8cb43121a45c45cdc46308c2117c4ae88fd1f8204445e34b4388be29aa256c189087a12b459ed2b91583117c59647e9831241b494684ad9e7e1b0c21e8569126612b2163c2c70c4d12b63618b5522e9062642f81890d6219f42ff86dd1d1a4b6c32f418990be1ac433e8189095a1fa42b685549257007471886748fd31aec3208626895b12b442f86b10aaa217c33e86b10adb17fc83686dd2019155699192e320d912b60c486bb0c823a7416387e90c150b1e499892b0c4506262d7818910be0b1c66b8e850d76193c3148f552612388c1cd42c78312217c66b91750d7621fc78e809b058e028c7e386b10cfa06e4367851f09aa154c2ff865e858f44943e087c30ada0b1c00b41b980662a1a0c4c5af10be1aec7428cd705c21ac433e801f257e0dc448c88ef0d9e1c042ff8c8f186a06e488185b30cbe19842aa84ad031222448419074923339cc18048ef80f22a2242dc6d1264520d65328957118d1d7e70a8e5110c9182e3058a7b002629f2305c6dd20da3854989801314d515ae2b5875e877f29fc04e9175077e10f479f88550c1509de08182768c1745d43058bdb158a3b0c2b4893316a9182e7788a6c8a6f18ac7aa8e22877f39fc2d78a2b14fe2acc0f8885f0cfa2ec4358438b9e7e10f427f8e670c550d7e5b88080830715a4499405f8ad20072020ce8515f2017c42f807d00fe0e445db401f8082007a043ca1d078629c2020c04103060e2c262401f876201040c184c5010e0efc361860b106a13e4311807d042e01fc48c845d11de0ebc99282790136007c74084d510fe0d7c29b8539071a216a00fc07d0aca157c00f867903c2005a477c07d021e37dc47789330ac2083c33a491992320f0c4e6cf6510d124665c88a2291df23bc1e1890d804a2862477cf65191920d636180570c9e3ca45b884ff04f2094422a82ad0f4e20d48ba460b9736193c3134183877e1b0c043807d07624cf4081890d0b5e182c128862b0b2213cc7d380d71952053c14e83af25f6401c0c186f10355182e1df86c3020609dc0208087267a08dc305890d123218ac26b8591056229e49058e2314f50ac61e08a3b1b9e28c213bc4f91cad021e44d8e7f087a2fac35d83bf0082131404391b104be273431583c30b2223bc711831c810f0efc03e807f0762010426280591cfe2fac13b80871db909de02b87a704ee0ac413d8e12939b01045f58a29077e01f403f84c500b228743cb8e7f087a1aec11b91b104be18ac51284d716790efe02083b11e7e16bc1cb8395020a020412d84c4854f20ec42082a70f5509de02b87a70569010653f8041135a28ac1df89cd1485010653f8ac10082290c1df8a2b267a040c2d7864505fe3cfc66b827680832b0453f83b11686335c5cd810500b202040208bb910fe) (ReplayFast.packedGroup 6 0x6e426801b188a0dec72a406ba21e226c06f88490e724d9c53d8a8b157e2a64030806a83470274887898914f22adc5448ab9152e1f3466d8b73272e01843e78da481bf365400d9209188a138c01582f1223e17dc2c6828313b501c600f8bbf19aa1aac01283a501b219dc22e906c804b2a640098a9a803f0094165801f00e2309c64d887e803f007c53f82c70596007c5598071056a01e45474071803e027201fd11319ae101a00fc01f0596025c01281a3149201c452e836501be069c53884fd007e3ae20d3c1a3059629dc03c81a300e22974165801f1492025c06f8365004a1ac40d387a110be102410b41a78d621c92038c2cb034600948ac887f00e2326c538407183460b2c012915910fe29dc00f81a719062d9c6f387f308ba29ec6c5831f22ba13fc03841a783460b2c0128a770f0a007c5248975012e1ac415a885f14f64abc8ae8cb7186633dc49a8313039213fc456850f0a39068e012837d1936069c1bf837d0346007c1658025083e00dc03c8a5e883f025c61f8a650816037c3d082179bda0e020d1c01f05960dfc0d386b110be10240d18097042e07a470a8a5f10da1e1466e8515181a3db478488470c0620343b88ae720a21dd20d1c01f034e00941be86b110be33441bf82cb012e30fc5328eb901be13dc9758e1524621b340d18674834f00941be8c9b083e0df400f8025089e1b3c28688691d1a069c872845d0fe610fc8ae8441176e351c3d090648a3b086c75c450d8d9e379c242cc6b1515086e1b3821a889f107c16581b8883f0dfc012801f0596025c358840790be10248ae84ff0c5603644ec437f86fe0b2c00f85d086ff0b2c012837d003e29441bf80790d810dfe165802506fa007c15a911114aa281c360437d8596009443f8c2722b20df422f8b4510690df65328a6914d61fdc64186b110ad0c5611e87568297107c5854025804a29fc0a582c794da0b2c77840478a16277a012c01f0596025c0a58025085a41b47468b3723f605340238a5d06ca17fc6d74047862e4f2401a85ff058d009600f82cb012e052c35882171a322cdc0128315109e21a443291fb029a1fcc3bd873715da217c2048047178629741b289bd1b8233049448603047a2212023c8650ff221a40d485230c12118c5fe8047115a048432288c11d9e189c046821901ed0c5635882cb003e085c99140479c2a181c50c8931127207c47a68046842f1b347a88f6526f219d422f8d02834f21a422e831e8297052c00f82cb004a19e48368e8d062a0dfc8ac81a710fe1fa41be885f22ba110427c85e9042e1434315437f86fe0c5c2ff8d2916ba1d9c91a8e3307f73a84046400b8016131c4f9437fa53e295218ace8d062e261453b8aad14a24f242ff8d29058f3a8439b808c82970b2c012814b18ee0ad4358801f10c2457422084f9122e18ac78f90a712210ad6358915910fe217c1fc915c83c305f46bd90f282971ac400f885f087e457427c8c96822f452c3f640258296045c0f08a7f004a29b20f0c14b022e0b2c00f8097085a2cdc746906d270e47ec18b8863029a3804663837f07020e14204819710be19f466b8e5926f60b846d2414d889e29da0a5c1e10d62045c35d82cb003e215c42f8409124a114466282f905fe1b0c315862301b2193c0a5814d0f8620a415a8ed31c9229b45238097071107861658ef5022e1ac40f0862b1eaa41540d541e1803e0b2c04b86b1058e187c99186b11ea24de41b28eb8834f1ac466b843f20da117418a4117822e1ac466b843f024b19f42b641178d760b2c00f812510be457422083f90cf20fe48368e8d08ba1fcc6c58dc3034e189c315864f1eaa16548eb82d307f6147406b85c7022d069e6c580f70c9e069c78f8fdd0afe188c0f08f550b2a475c169851d09090fe62b4801d02bb2bfc0bd9124824b04940ae86ba824b007c16583f91d1a41b443181250c4e18ac32784d70242217c204891911de487c2488cb719ca18e433d875706f6375a092c2cb003e0fe48368e8d10c60364092812110be102448c8cb70c71049606c82cb003e025c1fc906d08ba3a3443183170fe61aec42b83e1109e193c78f862309ae1004203840922ba11042bc84f30b2a429c87980bb063220fc3bb891911de487c2488cb70eae091409283830f62212c4f943f985961aec4d8885f22ba274431584d71eaa24ac8ad859503560fe41fd817b02fa35ec24c8afd242a08dc91e921f24892bf68cd87ab107d2746165885f0812007c06c89d102422bf47aa892b035605ec3668d7b002e167431cc09710ca06a4888838310960da486f863895fb27440908623239205344a3845d075e09b457e923d2232219466d81fb19c92bf64a9921310c619ec0b4463995ce18e24e8c64f1e3e24ac31149b182ea24ac31586230202193a35dc2cb10fe1aec39286b119ae182c42c82f9133b3a34486c7f30f851c9616590fc8d770b2c43f9158892300cc525442d8dba3462165cbdb05950efe00783c318510e2e4868a1a85970e2c1df86bb0c82188c277939b085a040407b80590922217c16591b1141e08d2248c38b0d7619041df860b058d10b6333939b003e3c7c35d86750d9a3d9a1dfc6bb0c82188c27c915e87170e2c35d83bf0c8626cc216899d0c4603dc080875922d63b744d88234877f0efc24886679d1a3d9c431906c89230e2c24886bb077e)) (q (ReplayFast.packedGroup 6 0x20c030889b1d160b42030c3b100c2131420186bf0bce13ec6b1859b19d2159c7d383af08f2222a041c09d0106226c18882d08107007c03084c5080613ec09a8d050622113c0418a7314f6297451985f70e7e3a5463a884d0eda1b9c1b685170347251430d4083878248ba030c7a31d4900ee009806b003609f4030803b0152368473e8a588027004c53f8ac51bfe004c56280831d86068a041c013013901863d18cf31f89004e030866700c201ac00987af0036007c42786ab010613342048f3f087e11c43fc82d10a1e297441c8cc10f4637b2287c8c712e20bde3c082f688e3007c5398deb14c110fe53e8a9b14d62d0c52b80eb81d621a2030c06b0026006c0d1803b089a11c2009c01f04fa10fc0308e5114f629f452e85f716e6004c7bb89bd11fa1cfc3c08b2f16ea0fa61f48c2080c309f4305827d003e10fc03085f716e6336c9cb895d11d623f4188928d118e4c4c39f8781165e2dd430d87cf1842089415f443fa37a4b1a13ec5ad00d6006c3558815251a11745df8083087e45742f384fb04fa15842cd44cd8bce13ec28e4471a2261f0c66a85f3235a217a165c1c9039d04560fa90e280d704541658a7f14da01ac46342cb822a006c00f806b059625d45398a7d14f229742fb878b210627ec86f8737175a27841b6833885970b2c8fd88668597113c291801f1a0a1bd428792c680d7361c7b8811500d6007c77c8d050f5e336c7b386dd0dca1fe42fb8a6b2106203c39b895d109a23f41b689e1099a221215ace8f1285045608a82b508e2296400f8a9d15762b1453f82cb00d515763668b2885971ebc4ca8536814f029c165453793163a349cb8fe912ba23f445687370bee3a84426808d0436133626f84cd0b021572238c2b508e1032e4f0895d019623f44b042b59e4e04561f0801f022a29cc53e8a790f163dc439b91f317fa08862fb886721be073a0a5d0df16c9045603587af109e0454110814b056a14dc4c48a5311362b3417b457f8b164eda17bcb75131617dc5b9939712ba22b410d884d0e8622148948b090b1a0bda29bc14b0442045400d85230dea007c682850e8a3b15a42cd450f931617dc5b99397012622a44738931161601a477285d71dbe1d2c4268ba70a1b089413a447180d6219c22e91792445052e1108115003e25f43398a97056a29344c58d2108e21db2072c8a901ca3bac0a5905088e321949cb83fb8c5e0fea15ac47104431fe408ac01f13222a6c55c925d056a295c44d811513162b3439b876d1fde0fea08acab91d3226447508cdb101e1cdc04688a9114622b44269187118608841b48114856b0ad4238ce8d0f710ad600f925d15722a6c0358e990f5e336c407895d11fa0f845df87b90cfa1b748368b950b662f1a075c9c9118d01ae0758311003e113c0358471056a2ada035c311159a487c4ba806b067229743b6846706d60db423289e088e30c4423888c714d111c618887c9089f29f44638a6a8883137c6e642b5a3f63dda141c3671dd503ae15a884f003e1bd400d809d221e226c9048d950a461104141809d156e394c3e787cd13162dcc9cb912d12ba22a47f88e4b01d6236c498838906ce175c76f824885072e0c2fb87c90fbe1f741418b73272e336c8984441970617dc55f8ab90faa1f4c7508cb50506107e44e89db06ff1b7423840b189be0da410d8747115a02c47f942b58b5a1ee2035ce5110cd006e00d806b056a29fa01dc43d177e00ec12042b5958a1fe476181a31afd037e4268dd5164501ae00d806b14e229f43cb82b501be0dfc52e846714fa27ec00f8e2f14e21eb4140813886ff006c03581a31d1a007c53981a30bf20f8406f8a7d1002437c1bf40bd8bee3c246278e55210602f215aca791ee241ea06fcf7110cd01ae00d80df056a118422f846300d6007c20f8e2f14be1ddc29b82810f59107e230845f08c6068c746837f83461ebc3f987ff1916362c88988fd19aa217c8ae85791b8602ec5e340df856a01ac06f801a858f05d404040df8f1a118422f846308ba1fe4163837f14ce25c406f8a5e86ff0dfc4bc8a890bee3a34355873716622dd44568bbf1496101e10d907086ff1ebc427917919aa0dfc7f48093129620b409c851510923de43f78bbf0766294a1bfc89301bf138c2fb8fe901bd0df6375801685d305cc33a42b5856a219a165c6c5104d0b1e00f8a97003e41ec54142b58ff201aa0d3cfdb002d01ae00d801f034e29ac0358e2f118e1fcc3e092d30ec608dc60c8a57042f097c3d6406b834e2d0c535801b118e1fcc03583c107860edc5208a2914ae103483685690f8101ae00f801b034e2d0c5468a9b1572138c3d7884f1fe6313439b806a834f007c00d81a7042e3a340d142179536218c62c8a8c834f006c83681a3954a1aac0418aa90ad24572035cab9151a2644622858d05d22b7200dc01b00d64c4c94640df9dca3c4a041c6ab10bd01c6345921c80d7006c03592b915823dda035ca7d00c32d0c946401b813a49e400f801b0b5a1aac90392b91136229c682831113160e7c9cb8fe910be45742bc807115160184041806b027101c67f4898b272e22b44ae87cf110e392c5ba821a80d70ecc898401b80361ee400f8025177e33541d2826125b9006e37a801f109e01c404e910f1136068c0358025165617e400d88490e722e5436e8b7314f62db41168e4b110d) (q (ReplayFast.packedGroup 6 0x208c2b786b702e6217c2ba936504cf05ac3784213803e020c05b80610b7e0044009809714ba29845328a4726f20cd44368a6104ce25c4928888f0a82084436985170f3e2574456821b0eba221c11b8fde8023004415d879f196215a49698af9231e1552030c0610026486c0308083016e16fc970406180c229e4041801314ee007c39b877b17fa29cc4ba881d04263d9405e421380262732030c083016e16fc009801f00c2117c0a691fb08c2118c4b88a610426025c52382b584ce1cdc3bd8bfd277a114445689c5043609147de42138b7e117c530845f0b7e118c23093791fa21cdc3bd837117fa21943f9821315f201f415a42138d6e1ad4708821280c32e440304213915222d410989c1113a4ed48c68bae81d7102c07540618b8e004c5568013003e020c05b85bf14ca21a446383a5012e018452843a590d21b341d285810d6e1ad442a808109d60ec41e0839504b628ea275c73705de13ac8dc884c89d70db41b584ea8b03160457c44eb9096261433e890909d60f3c51145c78026007c5c88a948b7f05742df86b507f116fe804915d0802101423b82cd002e02042b786b70b7d15d62c086750aab1adc04044518e6e1dec65b93bd109a275c4ae40b7802602dc77a42118d221bba05bc0130422155405b42c3952a29cc01b8a6084230f8405b82110586379c53d83478cfe1b4423e93c91726048e2fc8122858702dc0098e731d19084605b8013003e2a5463e8c82816f004c1a392a307c2004c1a38aaf003e2a6453d898d010602dc36a8451012e29547328fd10a32145c28a8a8b10da0cd4108895d115a28fc475821b07660b0c38f89c488a32efc33e86b518a6125451343478e7e0d1a19ac6d71e960cd2108c79f1766084483385750de212642f185bd107e00741aa8958881f1ad442f437b92b2217a1a3c347016e020c009837b1772103c67b8b830d9a3d441088d1d1fde072436a907114760d9c3c3808d12690dee009837b213e0dec009840f976234721bdc347016e2efc33e86b70d6a02041308c5b20890d1e00f8013253e2a5205bc013016e3bd20c8c1910faa1ce49de89d5109a0da43a3861506f6482a091c613194a2cca05bc0b7024633dc53d4123816e3f2c00980b7003e020c40e921f0246089467b886d1b8e17dc3698c591b660be6873884d1156031c46c8704844b33dc557412399ee2a6205ec1a90bee437c6ee8e65109a36cc4ae8b6506da0dac05e8ae7068e22ac0918704816f1b7436a80b683d3174c4a788eb249d02de0098aaf155a1ce400f8a7723721b943738e730ef61db44268b7f1a3a231c7f782250ba6253c47587d5057d020e009887f016e2acc17c808319062882041c083002621fc207885710b206c400880b7003e4b2c0f484508b031ad4343440f816e2aec17c801f153a2b140098ab314fe265490d85f70c6e14647e8898b10da3c4a17ccf27016f020c009887f003e103c008885910ae06c42e387f3016e29dc5248c8314422974228907d03d30bfc5fc40b7802621fc041840f0b8e1fcc05b8777003e004404b88570cfa21640d884090b0207a464188c714424b1c5358971148e114413382e105f20bfc5828bf9103222cc18185cd1fd9171e42b885903621f0c3e082f9163a02022c0c7af109e26142c0440f802621fc00f840f14e629dc53e8a791ee227d41d28a4910ca2e9c39b85b38db61b64433907106260d945b2426784ce424a207c84f003e004c04187af081e025c2d98c390ff2103c0098e8b003e3be442780830f5e025c2d98acd112621fc55c89f50b8e3e1c5108a6a8b8f203c40686db10c64ef481a82ef138916ce56688930b032a545588e2905ee2942207c01310fe007c1d28581081e3be4641440f90ae19f472c840e8b03004c43f83a51c523a32292c7c30f8226fc969876289a7118c2308f1288f31ffc303402b805a00a401584d312d9103e42b83a50cfa439c01b86d11b562ccc2928b6c81070274009801b002621fc20782f51442020a207c0130622231c43f801f130a2abc54a8ab10c7a4ccc41a87cf10ce311c9cb8c710e7e2d8422e84630b56174c04b8a51115a23ac4d0830d13ba1ef472584c704350e9642c88570d6a3cfa041c835254642cc915875f14d500ee3c587df272e439c5c593bd12ba27144eb9092803739449a14013803e004c01d8a9d08f2020c55d801b17d629641d28a6c87db1dec51240c39f7a2f4a01dc01308f2030c0418beb22ae00ec53c8a5d14920e9639b86f68077004c23c91570186020c5f587af00764f247f78bfb12ba23ac1d2845f085a0d942058f2f18310e962fc8beb10e2299c52388571d422e541d241b7818e2f1a0c5c8ad12ba3a843bd822d081e277c005821a8187020c5f587af003e29cc526889b152e3484061408390e2020c3fe40c3a2ae298422f83650816306470a8dc105de4ad41f68383047a030c32e818b036d147619b82f121dd143e1b487471baa1d5a23cc01310e21ff48ab86dd264511c62fc868b1e31113e36e9146874b19f466a83a50c220b8426f8482887f00cc54142d1a2222f9c52542398aca166a041cbeb10e2455c42c8857047233440418cd4847321c442b823910b109f63f9834b19c904d63bd8a5281070bfc58287c70e1215ca035c17b0dd619d2030c40b139100ee3558b7c8037455c009c03b272a006c035803b0026) (ReplayFast.packedGroup 6 0x1dc059816d182a0b0a16dca6914c21e0439f849b16fd0b0e55782a1952a30fc79940b381660644140803701a2000c23d927905420e949468c75016f1c3c2ea8def05b6292c9588a5e816701dc0c88281006e034400182c302da02cc05b85f905ea2abc61f8b2e82db1e8c00183d1086e11ac4b1847f186e2f644d182d9237e09e40b6811f005d0b0e188847b24f2320c5578a51152a311c7bb85f90e7e2fec5bf86e31b82073a0c8c03701a201dc3a48ec303a2056c0918ed325ca291c5328a19146203a464981910a4627c4161885f0cfa18645848c0b09861cca161c00308122d3c27d89d8832328c43cc8a4701d225c43d78749109e149452f87f31cbe17544f881ed26da368a0adc1d100060f440c887a30eba09744ac815a8323000c49f80570322217c156c9590d6e1ad496692d30a021f0497e8d670b8a3e5c0ea419180062d3c22484a7160e15a42bd8e230559034603b8041007f00fc0c8831118be1ac433a8f1f01a218aa150caaf17d22a1a0c8c1910da200fc7db4191807e00dc4ab8e8c807f01dc00180e1008201cc4df803f160e1ac492c403f80ee03840208073137e1f0c3f98c83007d01ce001876309fa01ca01fc07700820384091803714a2089c7468a650fe600fa0b3c0e10082295c9ba8167007e1fcc6414183806e288c5288a9514ca03a42fc8ca7242d056e332885e81c3000c0a8807281a3000c59f81aa80ef000c0688ab902b60f4c0118077088e03842d78abf0e720c1203bc00301a2056c1e98023157200dc558899108f6213c52b807714824dd47698363048610dc458859f03c63d3400c407781a200dc558828106760344001815b07a6008c55c8037156201dc39b884d24ba17fc35881d10305056e068815b00060f2c0118ab90e6e21342ff855524b9056e01b80d114522ae45588991000611ec4278a57077a0a843c78a4126ea3b4c121896302b63c7c1618abf24161f4c26b80191096064454d862b0cfa2f343584191877a24f40c842c383a20b0c95642a1806e0344558828105420cee55f8ab9159a0c445fa82f5251a3edc65b83130392253c1118eea8543000c06883d1004628a452b8ab90e6e213492e85ff077a000c03982a10d622d3c27c8eb8854317fc43040d181a200dc19d80d1006e1f2460a8aae81a30a8406880e180061da47e78447006e47e42d7885f01c233ac20682550f8e164c960440d99d603d4132807f0f8e1b1c2b840e18006111c42f87691f9e103412886b501ea11346e140d180060a841e587691f9e00dc26884eb24e211746508555021203444f380e1075e1adc08f81dd0ce9034667580d1141e0eba2aac003088e2182275c0031f9e036422380371c52217c33e92f31d1a1ac2268c2a100063f3c223824718ea1b3436e885f0aea1ac4084447f800611ac7c2433b86762ada150c2a1062230e4150803712f50a8601b82a1182a11fa24dc7f90b6621920c1c18324b1125e9bc8c7488ff00dc528847114ca1cdc4db8c750c5e3702238cec303a110f61de8a26874b000c1e8843708d6258c61b81751346103c0404347943e0ef4526433ba426311a19ac9330c550c7e36d8b648587000c2358437063d0af62ea870e857717e433f900e848b172c5b241ef965219d40bd801683a3074400186b70d6a02040f3c2cd15bd07460f380028317189c7aa893282cf21ac0014123a47202a205bc31103a22a6492d8a4d18ea0d9437086e3109a196c49389fb0f7a0af477540b394d6291c5348a610f021cfc63a85f9109a1b843718367124e1d4c946408386262082030c5f7149900de4c78002803f08dc0b340139c0e3df4426401189060cec1c24003803e004c04180b7002201840018a7f15662a740598abb0da200dc536886510d21fcc22e818b03dd02ce52c8ab3132a0aec1f0867f0da24f2458485f90c22137c7508db10245000e00f80610026004404180b70f5e213c00180b30da22d9c432845d0fe6062c0f782c3042719fc09241ef8a6213420c5c2331a8e1e8429240b3816e213c00f8013010600440308003130a29dc54a8a51279217e423880b31612184426b875b0f3e1e845438a3b17f63fbc7a184d913f902ce05b80610026007c33e885f0166219443487f3029a1f043e1915d0b2217cc97c40b38dba0042001c0970f5e02cc001821314e5000e3688b67279200dc1a38a4d152e000c72c8c530e022db40f7847f172622dc39b818b109632420c5c6611f662132001c037068e2a5c526897d0da21a14340818b1096196432b822d0936221c001938d16d9062e3408685006e0d1c54b8a4d12fa4f2436881a916ce34845fd847d109a22dc4438369066210740c58337279502ce4c28a77152a294455693c90bf23a841228b090c26184405984df1832222446486dd024509165288a77048a117c95a86551c29091654a8097172a294423885f914ee4f244c2881d0dba06a44348bfb08fa221c0c582450662183c64342bb806e29b2030c011016e1ebc009801f00c229cc53b8213892e049636885f926f60844308865f03522fec2608e7a80c30044009801f042601840088013024a05348364125802210f40928bbe84272a545b3803708ba29845df8b870cfa056c5e64061806e0d1a008c0b70106004c00f80610b7e004415d8ed3042629b215dc5bf0f422ecc717875d0eb608cc711825d09e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145474a90df0f5e421492680b102da035453c889b1e1a17d206ac00313122af42fb8e950a2a49340588a2501aa001c5338877041a077c9e38fbf15e6458a0efc00313122af42fb8e950a2a493405890df02da421482d881d06c63c346b6416d98c2060a058c5f7210a474c28a905b077a3e4c08884d911061dd444e8f0d18c100060018167008e05b48a887770bda148c55e89890dea207400081210c8e014c48e85590aa216ec6cd851b17ee001c1d580cf033e05745334001800617dc55e8a25077a4ebc8688c1b01621d043a180008163000c55e800714ce289460d85f701d2184c344867d21a221341b383690e6612f425f8ed50c761b34087849d04f232e40588a7915ae08dc0c2416d8006148c55e89890bee416c0b687410e86077c51281d121a23c340368483125213a430a41dfa0b617dc1de8f9321a20006786800082db000c2fb8abd21be001c74a898902da060c7f7880f04421dba0c1c5f7109a0da41b3808d15ce461a0b6c0030bee2af4426836906ce437c0038a6720b63a540748c0b1f26434481f867d0e6612f425f8ed516ea31843b886cd246a44b41368eeb093a0b84140826a808f059c02380dfa47a037c39b923d1126060c2fb8ea081bf000c97b8a911b5a030e39b80de808f059c0b681d1008e1dec06141d191360d8c9a8891d010a077c9e34191a77a060a061d3bd11260642023c00302ce011c3528b9f06c5011e00187370ef64bdc0b68167277a21345fe90df01860a04023891c8187000c39b8999148a36e4061416d8a46059c37a816d0ef6416c44987e70bee3a5486f88e483231cdc0c1c7e720b61f9444e89d50a1e21320b6c003133228b497b83bd01d21dec39b884d18820d9c1b4932b17fa42fc26f8bd30436221446888ad112e3fbc0288ba5026d059e0b38a52813321dc1ac83d100ee0abc892827b013249220b3c00314b625b40308e952156437c071415ba1be360a092c1ab0ae21272020c435008102c636f8003077e033c95f8ac3255628b497b8a8112ee4cac5b9884d01d23a8419884e50162107c2308ff2819f000c60040238bd619344a48faf040a129474d86508007000c4c7802280e7033c25b40378926005c10284b48047008c01b89bb000500de0018023180a01cc6af8037095e00dc001847b1da60494530407380e6008a0a1ce2115b9008e01180e1958a03463fc89d2806f000c07080370f420342092c6dd0cfe02de0a1906c806f049401b80e10006056c5cf8073087e059c06a8a5f17d610fc2488365016d056e0708125006e01cc0ad8e73246a27d463e415b81c201cc0b6803302b505b6070800301a30d64001887301a22d3c70c885681a3404c001403781c2059c0018873006e1fcc068893e806f00dc001835910e6210468f8f0f0f81059e00183d1086e11ac80540d181c200dc00189bb024a320c0688a9482b71e946418a86824b000c60280e180462b143fc803713a503466418aad187e1cdc82c40b78bf2487c42640b3887a295203bc20508e612e2039c9410005010624984b680030004399403f87b2081c07f8158804b13dc0b94023806e000c03b803f0046111c4d68fcf0ed2100c06c825904c203d4020840f004a3a346d589568083217c6e1844d12b1008e01f8077006e000c039804107a602dc01180b303a24dd4068816c816f01cc03b8037016e0aec0708ed3092d038601b807700e602dc092803f00061c744ac8167062230e205bc125008201cc03b8037000611ec05b8ed302b61e7452f8a310baa37840708a69188e3ddc5c5831e816f010401b812500e601dc001847b050205b4188818310ca219c93c80b68307000c235896308fe205490b89590d6a19ac12e8c810592133a0b6c1d1055a059e001885f169e1124225856912864bf46b384991651049601b804100e601dc0928aaf02ce0aec1504167806e04944ab88b8824b00dc039803f00ee07440b38a65050203444fd863d1c522a1c4338467027103860e887ad1c5d0106039803f00ee00dc00186b11dfe2cd403b8073006e03842ab80411da61fd49b1404180ee01cc0708037000611ec140815100820c4445c8b4510ca0af48e140e18d62000c070885f169e13fc2b48e2a80e700fc00180731d862a6c2fc8125157e0f4c0118b2e824b00dc7618ab100e62a6c33f87af0249059e01b8ed308e22992068c0030e3a1e8c0298bb30eb6298c2788fa680e716b403b80d100e626fc4ce40d180ee03842d6404182a249e201fc077000600fc223876904c201041bd40b3a4ba2cbc55f4041816601dc001803f1f9e036401b8ab11b56010454d403f816601dc01b80d1007e4dd40adc2bb030500fe059803f01a200dc03b815b0e05034601b80b3156228a452b83bd00ee387454d816705e902ce03b80370006034405983871f9e1da41e5810904b209847618959003a19d42de820f1af61c3459240b3806e034403b800308f606440598ed302da07b415d9363148e29943fb82da8577000c4b1847f02f6485c4ac866d058a0b2400b817d0a3635220f6c03701a202cc09192bf1da6064403b879d03064d8c9728a4714ca28645188a5f0fee311c5c58e5f0baa1b6c0f68333104d060e23f89bf1f4105b601b80b31da606440b693631bd229920b6c0d10322000c21b816d19060aec8de416d806e03440598ed3030502ce0c8803701a2) (ReplayFast.packedGroup 6 0xdb486f89e112aa2574694892f12d622120a1c6df003103be9a884ed16d644cc38683571d35006600187371b72291452d899922a200047778cbd17fa0c6400c8ac7141638ec3bc8b47174e219425f81c917a603945b2401980061ebc5228db91dde162c39b8bfd197a296c37a8609103a00645408cdb12aa25343f6841d066e438c19880ef025a0a6200cc00314b629146dc8eef0b161ebc40e814314de266423d801908d6000c425873717fa2914777899906160b7c548863f1f550c2e001887709ae266430485230c822dac79e8055097a12fc9cc8d290a4236043538b288287000c4cc830b02850c660018737197a266494e812710ca219c7ac81c901190c561b28b5a861710546fc42c98a62158c8b242bb80064802156c003150229bc98b83650816231c70a8c490e4e0c2c63d88f320720d02150c7c31ad620f418c835a84eb1a0c37f416f9746005a077c067047e0cdc1d98389091e0da40fa913d01dd037e0cc819b07110106375816e8077082c020402b90ee0f4c106864323da2a147a7801680230d4400b4001800600048ff80030002338c01580110559004e2fc80128023000401580df0076004400183b7119e3272008c0df159a004201dc003000200ac06f8acd156a2b1c39b87df00764bdc6da8ea1109a0da43a382ba8077000c55a8ac7133200ec15040df80063792015c0030002338c00180010056037c4c48abd14a62ae453c927b11362b34429869b0d3a28146c38fef0fc605fe1fe888717fa168c0bf88e30e863b7c13a40df800200ac0018acd1eba226c44980df0fb61f9c53e87e50e6e2ff42fa40df80062b347ae889b112638ec56382a10f9214da015c00308f600040158acd0592037c4c48abd15122ae46c38c7520b6001c3f187e110ce22940e4891b08d20c1643382f586264daa06fc2c901be00aa164c00300022b34015847b0dea148c17a82c913122af455c800720b61f8c3f08d87168e221c43281c9122a11a4048c0910916029a17ac003000200ac1b183bd233e191c10685dd1712014c4b3810f01b217dc90686150a16135c2a485e10bce005c43a8081035a2f62164cacd08f60044150c003159a224c71d8ac710ce3d4c4328cbd039216ac7898e4d16c906460038e3c8057000c7ae8001832200ac000847b153a29640018ac91566486c2fb8e951cea21a40e8c1a902950646001802b14fe00042f8809c8157000c559906b159100ae00180010056293454f800714c202ac15080968157000c0158a4d153e2a5c0008a9501562a0c69a87e712fa20743f28887032229cc8738bd108c232dc4ae419180062a7c52687e71a6a25f43f2888711ea22840038a610f2211ec58a8a3725323e3473c84dd0096269410d901726f500ae00082ad000202ac06f81d080231f9c008802b03210046424801083a3000c52d896d14a2292c34984e326f61f9c42986191cb2065c47240ab80060004055809703a2293454f8363162a0ad60038a6083a300040e882ad94a6000c55689f91579074600080ab012e074415680ab0002074415a82c305910b6e3f38cb711c90b26349883285871a4c1ba8cb2856b261439b91b901a90ab6001847b0ef61cdc91692f716e621a46e08cbd0295074604b847b01862942055c00301562a7c0008a95152e29344be8523103a1f9c3f28d35110e074453990e717a211845098bc312b907460018a9f149a34d43f2897d0fce221c47a88a11132001c530847b162a28dc94c87931cf23e340278cb711ca1b6c56540ab8006000440e82ad0156262455e920f155a39d45338c0920b629e442986df0812109c3d78d6d0b0e43dc13540ab800202ac15681d10006266455a8a811fde439c15a40ab80020ab440e80ab03a31f9c0e8936700221dec0c841d19092212c3bd81d08157000c4cc8ab50ef61cdc9de8cbd01561144426914b0db6418c9bd89d51e9a1a5444e40ab8ef611ec1614011908e1cf439d80ab00210b0e0018b83109621240e8922d156a21a45b980bc855b000c52d8a5118da030e00188cf14b500060008abb153a29641568a8f265a17dc3be80c285770dcc3ab42ad80022a7452c8abb055a0aec83942bd87720af215dca9d10960dd415d87510c290aee001837306d20d9c39b8a9d15921d5c15d800320b62b22156c2ad00022aec8398a9c855b000c0008abb15921f9c0008a5915762a74156877f00062b2454e905b06d20d9c4258a4315762a743a3861510962a7406c80e91456191c029891d07aa0554285810f0c750af65cf8a42855b29641568aba85771f9c3a342ad800617dc39b81d1159107b649a8c331a3a0c4c4f041d1a77a21343f3905b0a1d00060008a971a4207440f642a1962a0d8a0f6c003103a1bd44be8a4d153e2a0c026c77b205a2ff43f3851501aa18043018ba910960d1447288a9142225140ef8895077a01320e8c001152e348452681d103d909ae0ae91ba841f27844ef42079d4240b43f387e5000e1b74699906d113a23944f98883098e18fa0f6c003153e148c3bd897d0fca1f9c0f6884b03be059e300860302cd07b60018a9f12fa03520e8ca4d03a20d1a0efc4291a5a214a0b3c06d113a24a444184e7062903563bd902d17fa1f9c4268ea121be0da44f088e50c76277c573824307760e4a023c6890bbe0eaa000c167008e0004001923d157a2a244c492410bee)) (q (ReplayFast.packedGroup 6 0x1b4443487e50fce1a0c036804d125e25740e083871b4d037e0018a5910ba2b22026c7e7068500660018019157a294c0268ab9000e299c3f18989000218246c387cb10ca2adc3668c39155a059c53c91cd272e19f43f0833b01ca26d40f786750ae2404406f817d15e208dc397416780062ae46c38c39155a2af443286cd0f962adc5a3845d000e299c761814b8d4e03940f785691a3501360018019157a013436f40e58d4e06aa026c0030f5e00640728a79009a1bd455e881d14a62624000860900cf30242c6800717a23a5466d8fef12ba22a447e88ff120223343f5806721c60bc435081f521e22f1a072c00300322af4529800701ca17fc36e8865101a203c836847b0295045e43b828681cb013400c8a53000203948a88b9f2479039600186a710ee2af40038a67019e48d492080d586322192067c15d00622b4c00e404d8006006455e8a53155a013453c80cf0d063022067c00300322af4026927b14f22ab440e8a531312484c08e8c090b7230e4067869706f235b417887f314ce438c1c48d8b15da057425180d901b501360018019155a2af440e8a53131200049098c39246a200c0038a6710d2117401885ff007900c60a1815d22c61002013c6d104e900660018019004e00043048f5d26aa000c5668737112632743f287e71a6a25bc06a834502cd009e08b801900021dec44980030ef6009c52d8a5114921f9c873916f12dd009e001877b197a1cdc5fe881d004e2ad454090e712ba039494f86010c0600c444240278ef61cdc5fe881d0c121f9c3f281c512de418c02686db0e0a0d1401341c59a6a10a453b8853045a090c06f4117822e0dd43bd87370fce224c00087e517fa0ddc69a896f0db6418c43481c506f50e1e30286830ab6198a1bdc81d0e0a337401343778c12013639b877b00990dd608b877b0032224c40e834086e71b340ea43418ef61cdc5fe87e514a21f9c7a88caf12de0c7e0369063068a4b6211ec56f03a9045e001801914b6000c3bd8cbd156a207494f8b91158603942ff86010c06045c537815d00bf11ec5f9867d00be459208bc0030ef632f439b8bfd133234c44de8885047a1d5c2c5811681cb1cdc4268ea106d20392103c15d22ca050e35783f881cb000c4cc852921be278200cc0030002039400c8f5d0c122b3437a88930e6e013602681df10960352026c7db0fca1f9c0264049959a1cdc5fe8893040d00660728019000201243bd889302850aae89283a28287207414081430d4e08b452480070fa2297453d828380d6057433a86cd0dd221a45e48016845b1dec65e87e50fce0324831846321963cd42d040c98ef61cdc5fe8cbd12de024c21288f70192214a0a1c77b0e6e2ff465e87e50fce0cec1038a4880931dec0a1801906b221dc40e80e50dea00045cf889305061a9c0248007045a0d02024c77b0e6e1f9c5fe8cbd173e0d6443b881d0dea292c28a907b199a0d143f9826d12de28440c38049249217ac2f2808107a21c3469c84b285071dec39b8bfd040e0a0a143d2491e3617ac68d4283973e1242139c2730836265a139c7e70ef61cdc5fe87e511ca26e44c1422d80d605748928675003a1c6c37485690555050e36f80e580061cdc3bd8a5b133200641408001197a2ff40a18273150208b45638e3b168e2e9c43281c905060392116c00315021ebc52d8999103a00c439b877b17fa32f466d82868063000c39b877b13320d9c11e8031045a0e043ab819708250a1e3bd8737011a277a08bc00313322554456894d0436045a139c00305021dec39b8cbd028626641398ac71c7626dc5a3886503920fea139c0030f5e1cdc3bd8bfd197a0a0440e82730d4e0a1c5d58a91068a2554456894d16763bac286823d0eae162c08b42878c82210c9a5912484e7000c36e8e8d0bfe1fcc42193268287000c4cc929d1586049c43288670392174c47e8bfd115a2cec74682730119006600091510032050c143831f0fb6290412187e50fb61f9c44986f50c120dd218fd1511126000418f87e50e6e2ff465e881d0fce1bd4304837304860dd669f804d8e6e01340b380d486e71f9c5198cdb18122394454837720210cce43b9125107620f42f28010863f20748a88893000e1bd439b8bfd066628c4103831f009a28d2199d1510e6e2ff41218eef09ae21dc40e91511126001c37a82070d4e0ccc3d5834100d605748928675107a1ba400843418e6e013452f43338d4e190431142078e6e17fc4268369040d0a1e0018143003245440008f5d16720a1c199433b9f5a3d7c44e4333948e2ff481687e712da0ccc5248cdb11ca061c21290cb10a6117433e868f02ba0fe478b80808667291c5fe881d145e1bd443b83331ade292c28a834516f61c4450b4333948e0c7c836845d10ee11ec5b58b650b96285a18fc8770d4e01ac82b80390dd2173c00b4245848a41b2143c00307c200648a887e70fca2ce44b68f5d02861ebc37a80010c120a1c5248d65110210b422f90a113690a1e5178bfd205a207437a82871dde135c18f8d6f1496145401983450d4e0cc6388802b142d0c7e43b8a2f12da19040778a1700aa4e642858d2913da1a9c18cc6cd20ad0a1e5fe902d103a1bd411d8319149614546668345050e284218cc877205a1f944b68319109a1d5418540ef90ee03ba18cc5ff0c02180c353888520ae26f45b4430b9096) (ReplayFast.packedGroup 6 0x438c17881f121e9098e131828106f20ad415686931ac90ad615a838689bb01bc40e847b09ba0f8458a8b830b8e29441bb91b920b643445b985c9086a39cc55787d9165e08844508e63043517263448c13075510d623584348b8f01bc26e8b1508f615cc467847c8ae711ac3d78213086b05bc0ae87f322ca21942b4837282df057431887c30f82282457682d30ade10d40b744dd88f601bc131845b09ba030e0618a4c89bb0d9400384471be60e1a22dca61119e0702131ca5106ee001c532406f82ce01bc52c82631da629b422d83b7013a2acc64d80f1151e20444098515138600d40ae86310361116e037816714b2098c7698a6d243604340f0c86503c221a2131c0fb076e02b604e8151015903ee17d885d076501be13183b701f63b4c30481670e92207426e806f14a20ddc4c28a7714763fbc66d80670f0e1cfc40189351eb20232037c06f1776439c2e28cb71fde1e1c45188c319364a7c4c68a8b0a2a1b5422d406f876e03c43f9881310ca219c36686d108ba07bc0a1815d00dd13762b9816680f301e4103426382ce03ec769847b063613741318a870aee00cc103426382ce11ec18d82630b8a1e1c37c898d151614541a286d513da07ea2e2d29f147d098e13182068b771acc0404577955e1be451d431ba6f221a40d48bc31936297c1a28b648597090c1fd40b78da21a0c05b42638da22d9c43281e1a1ca11743f991130a62098c5db8435080103ee0b382cb076e03ec5288c390fe603c488840fb85960edc0b384dd01f602b423e40fb89ba0b2c1db8167000e15cc1db87a1050202b44a38bbb06361174604867d0d06244c5d991d103c102b63d0875b0eba02b45d991d109fe0974892808101f605aa2b9d0d317361fcc07844dd9936059a23ec44719ee0fea1bcca4914a20e4c523888106f2359218dce73044a19c45578a8714ee219c5bf81c9100a1084403831a8597059c3d083590596294461c87f32222326c09e42cb86b2059c3d082cb088e21943f9875b107e326c26b85c906ea0b7c3c2852a8597059c17d82ca81af1e845d991d11f4e03dc06b875b02e213fc41142fb8f421d6c5d991d109fe208c0b891648597001c16587a10f0a2b6452f42cb86b211ec3d0800714ca32dc1218a690eb62ecc8e884ff15b2208c07d816b224a04f2121cd1d19ee0b2c619416782ce000400c824315761df4547877f14862e7c04e83b303fa29645218641064229b4257855905f5090e00c842d0032090c4ca83b31576296453f81fd000e13745368167000216cc36e88530d1e013423e44afa03e0eca17dc5ed0b660bec051847718d2154431684ef09f215cc65d817782ee035a17dc7a50bda44946c5883f06aa0bea155c001055611dc08d8203203612bc0ec8531105e1cb2155d1250556005c3e085771eaa43622bbd1130aed15662f687a500a615641488d9b15ed074e2d985ff0dba16ec0e98641154116ee8998865059a24320e9c5b30bfe1b7455085ed0f4a415c39a81d3224a20ea2d9c6a70505137600c809c870311ac106808b07a646aa01cc6410bda4d2c276905700aa19442e08d73007109a605288111e35047e1ac83d10e1a4eec15783af096601dc08f826884870064121809c84cf11ac1ff42438032090c216424f8d4e033a121c0191576059c52c83b300021f9c3f282670dba17fc12785bb0b66290c12184dd07021024678866089bb290c12183b3132a11ac03984dd043634cc450407390ee44cc1ab843300e516ce00c85ff0b66059a2dfc46b022d16ee1d987e50fce265433e88510d1e22842dd8a430486137410d838089bb12f401c84dd151d00e643b864120ae17b401c934b09da3604105912500aa1c5c28345bb8bfe1b742d9cb9f1541093e2ff8737049e2962133c0190766059c52c80010d4e033c42e41b1828605742578f17080202040d881ef003a15c42b7826682cf059c00c83b314fe2acc52c8abb132a486c2d6d0e7196e21b44ae85a38fce1f9469a88868643001c1d94167803210b400c8ab31576000452c80df076602744ca8d3508d600c63e883e108f600c43688cb70352059a001c003064116860018b208b3f000c36445918006241a0e3c003038d163e00186a48b03000c7b74575800617c22abc0030b1d144e00185128957000c2554555800632aa2a8c0031e890636001818c8a93000c3fd42df80060b7a093c003024d14ee00187a88a6f000c9ed428580060a12294c00327a91496001913e8a1f000c71d44fd8006467a275c00325a1139e0018e5a89a3000c29d44cf80063ada261c0031a2112fe00186f2895f000c60344a7800636b2251c00325ed126e00193108933000c41b449780064aaa23fc003257511c60018f5288b3000c6ac4457800647c2228c0031eb9112e0018ce28893000c64e436180060d82223c003245904fe001813e887b000c933443780064a72216c00323fd10a60019326884f000c91340b5800602d220ec00326751056001932a8827000c98b440f80063d6a206c00325890a5e0018296812b000c04a440b80062662201c00310f50fee0018ac28777000c43c43b7800621f21d9c00315910e960018a808727000c52d4389800628b21c3c003153d0dee0018ac686ef000c55a437580062a421a1c0030d950c660018458850f000c22b427580062af20e2c003148907060018a6e82cf))) (q (q (ReplayFast.packedGroup 6 0x1e7c1018dfd0829078e552928f002e1bac0ae87af0dea1d2440e827f05c62e0c82d82ad0406193413e82570f0e0b9c604867d0d3635b46dd81e321c50b9e5c18a71143614542fb8b730163493405842ad954a4a3c0ae87a105590b8e3a487af154a09fc947815d0f3e0ab6101825684ff1bd440e897d00ce29ca12bcaa5002e1bac12b427da0b628cc50a8b7319b610846048fef11520f7a101d009002e1bac101811b0959095e12b8c090cfa07ba12bce431435079e2f6853e8377059c037801f02de0a8c01581bb011a042e6b783e108f606245c1811d0f0e1be454585f70a2a474c5b9924d021e042c0588a26821711ac43b820d07a643e48f6814f021612d208ec11d1c7d06ee015801f07c211ec0b3806f02de0a8c0c487490a4606ec0f383890946071421b83fb01d21e1c39f853b109a1054649836916ea162439941e782ce01bc00f816f054606ec01585ed0a460f8423d818910ee1d2426e81e70f0e324c37c8a270bee43446208c1b0cfa1694088873304fa2dd20f3c1891bbe497c79c8a3f0dce1b9443386150e7e2d9458c830f0f7906ee43b9351041a13b437486eb15a21bf400b4189946e1be454c416f954a124c0b7912500d61aa40f38ad082db1e14075c73f00bb2ff4121401f803e037a020c8770f420d6403b8332803f00ac03786f5103a017400f803b00820e4a01dc1bb04fd007e0b3801f07260e1c1ba84a303820b7c3c28f791c9a023462c85110dce07042058f03007625740e28e21110d007e37a8167103a007c4b68a4d148e018452590ab1e06434428a8e9521be1eec3c288a312ba25540ad924d119624dc20c81bf0bb614ac17384d903120fca00fc6f5103a089400382b5166e49442a08a5f1c5e14443dd86e70f0a14543d0810f249a0be41e980b1041a23140b680d91092007c1c2405d805601bc02e825707260e941c381c1082603aa12bc25704ff25b45268a49148e018422f90cb1e060bbc0ad42578dea06ee003888114ba25c453090d109563a5434e85f505e20bb4871818503763fbc3e2405d82ce01741c984a30382093c8b683fa80bb21dc0b3879f0bda01744b68a4d148e018485590df1e06360c17087d915a2295419982050dd61cc202ec47b049e2e7c02e424f90ee1e7c2f683330eba0814375847318862b4439840cf85de34746b6405d800e28c437c8a68807721dc3d083591a120ccc3f9820510ce117429e402b80de00ac06f85b3013900ae015806f02ce326c01d85b3011a01745259111140e2952046c375086e281c1fd405d8b66326c06786a707c2182437a8749103a017495f808d02f31e1c08ec7851469023671f817904e209bc08e873f10061be449a898b0119017630486f50e922074851805d23fa095c3bb915304da0ea46858409085e05e6619811d80ce29ea067c5b30f421a9c03589131472474436686e902fa219400b83eb0fe60d3a01dc02b00de059c64d86090dea1d2440e803b12da0e4c5248a471102359466d845f0912163486582e3090d00ee02082250f5e00ea020c3a506ea070420982ad05be3c0c66d8c490f0a3a5460c828f142100ee59b800700ce2972015c06f02ce00ec06f816700de00ec3538c9b0dea207408e840b07260dd40e082df0f0a24d41fd8041038a35bc710802b0712012c4f68c1d193214bc372858304fe176a01dc6a7019e0a8c01d411d80de1a9c0b38c9b0dea207408e8d6f007605e45238a4b145e3c0c74a85150f0a0d141984179993605e4112403b993635bc43b824f0d4e01ac00b8351007600ac2358877058a17ac27f832522fe18aa162d16301020b148e2424f8d4e1ba40d58561152505e643b86a719361bd440e824f0fe20be43218f8f1366189c375817901ed0be60038a5f146228643c28e950a2a0d14165c04b134d0476037811d02cd0a8e1ac81f710ee458c1954225800e297c37d8a0714d101063d081f70d4e0ccc0208822823b0d643d081f70d4e326c1e8811d041a082c553411d90ee2a1438684b8815702ac54e410d9812233c2aa406f80de0894769811d06f22a740868a6d15660ecc11fc693030711ec21a85f91b4d0476151822500de059c3a4881d023a0b2c5288377130a29dc51d84210f0e214c34d869d1fde1c9c6648d6d047e3c340c28bfd03050b2e40e81670e9201bc15182f8823b047454a42a388f60894769806f103a0a8c1658a5106ee261453285770b9210d2165c06f044a3b4c151847b0b4e10f40e28cb70f0e15cc16545a780de089476982a308f6233a26ec0e91eea1be450a42a388f60e1c54a8a61146e1be454c847b016e10d2112c06f044a0a8c1bcca7f0aea0272151ca9d02ce098e1ac8ab307661a4c3d0921b0dfd0896140806f103a1374131837914a22a541bb898514ee1084604869b0d3a2f447f787270b8e39cc55782250e7e1f647058c4b13ba23842d38b9d05461ef22e3c377152a294453b8c090d121a7434d867d130a059c3a4881d0f5e05746b690091e1a0bc40f791b920e244a4366863706ce27821bcc81d02ce01bc26e874905f304741bc83a504233fbc04accb7088e128c04a8e6518b22194108876705f10de60b38749103a1a4c5b7937b10a6396417989f9149243347f78c4b115235b445a858b1d8a184430c81f1175d0476526838712fa29cc2aa8d35196e108408e8fef21ce1a5c4548d6d116a) (ReplayFast.packedGroup 6 0x439422e81b080f32acc00f847b07920a04769807914d9030e2d1890480a72aec90d8ab314b226541d980530b5a29fa029c00115660ecc00f81151da629b4142803188f602dc103402b803e0ec440e8097005625b452886d50062294c0298123142e0d643d080c300ae292c15985150f0a0d1466e826d10d204443b881a9113d030e00f802b00a620740188a53193629441c9809708f6233c1a3405394a21b54090805302ce292a029c81d0062294c528801f012e11ec64d80c280630e4c4b683408057007c04b83bd006200ac51186d500a6059c50e40538daa007c1de838906c61e841ac8c9b068e1a4c37f402b8062007c1b183bd012e035c015805306c60ef40fd8b15010a27e4097c44706ea128c60640858ce22a1c5578e7318dd014e00f83b1012e0d8c018802b077a035c32480530f420d64235813d224a046c10091a502ae0a743ae4053806200ac00f8097077a0d8c06b87a11c5d00ae00f8097006204bc23e801f06c61c1c04b808504f200c438e812f05b2014c1de80d70f422074015846b162a06d41ff90f322c605ec1d3817c8057007c015800714ca29a492882c3165d04be1b187a106b22bec02980850e3a0ef406b82c906ee0e1c15a83e1025e19fc0c142b5870e1ebc13c857b04260ad2164c3bd06c6035c1b187a1103a0b2458a81b5025f04bc3ad42c988f6089215acb071c4602042b88fa7149d0896003822188b6299206bc0d7193607640fdc22503b9076664d80d70f420d643ad91d10eba28e427f8fa701ee097441185b505ae05ac892838f00e500c600f8363077a025c00081d9022a288c1c48965144a1b54434845d038e32bc01886de83b30ef40ee81d90dbd0776223816706e90766003847b039a081c05b81b8839b4de452f8167868a07ea08ac7a510dd037e3d08041039901ce892883e80df3d8c4bf403b8d062a52015c2b51499007e00f816700e60ecc52c802b14fe037c9e18a9c805701cc01d801f00de059c36e8115153a2b3c1d98a9d0d122964981887726a2083401581dd03b20274237879f0c62105c3b284fb09e22a8a0eec79f05cd045600f807302ce037e64d899a80e7007c03786f502ce1d2440e807304420ab424881dd01be3024344811483bb095c30486f50e92207408ac1151d7e077208ac4211a66302421793c91fde3eb434688cd022a227212bc03314e10886039801f00de059c3a48523193608841c98a49149a1a2436e90d120da3134732846108c60b8a110cc9b0442102c1d283870dba41b474a859110ca118423185170ece101c4564221903a326c06f93c319361bd43a4881d12fa0776746880300cd042e3cf85ed0c8e079c48e805307aa170c97691ef0102082440d40df92ea172453940cf8b16108c6b64073803e01cc01980cf149501ce01d801f00de207406f82ad021601cc01989790b922a0a039c1670c2e11ec1f0831508de185c102887703c201cc1648c168217007c06f803b00de088415681dd04ae042a110c01f01be00ec037816705f6059c23d83e104420c5608e86f90dba1212110d12503c2088488987c10d9a44cc2b18a92859317ac418853122c9095e892822105921f02110d125002e124c1a8811683bb207458a81b58d1217e4309802917c5037e00f80cf80de059c43b86dd18ce0d2a01dc0df03ba00ec0da801f0442033c2058393074a104c1b28e0718320c5422b8f0317f608740b08dcc819f08840ee801f02ce1d2440e825712da292422f80ce84af001c110c1dd003e0a2c0b38c9b0441077600f81dd12da0e4c523825705f22932187c8530832106c6b642f98d1243448368e95019a214a12bc167193612420eec03b00de007c0b38257000e0ab417c8007040a0e1c187867d1882304c06c83890c8e4d440ee83d302a50c3e3cf838709da390c1c442f99936001c1564257903a07044b8825702ce0bb664d828a85cf0ccc04e42e39d2a145c19f42a390a6106c7818cc88077007c01d849105460ab601983748547001c145c03314bd033e5bb90cb0d1a033a12bc5c914c100ee12b806f02ce326c00f86f5007609fe209906c84af01bc0b38c9b0f3e007c199825722223a3212bc25706ca001c1c38f3307f5095e37d8e8c844307045308689095500ae43b81f722c63efa00fc06f003e00ac0fac09d03c70574552928f1386005c78b8ad100d504be27d84f122c645941338175139605f2015c01f005601bc0b3812f12da29341c980612156437c0dd8a491fde360c1708ad10fb20a0c52a41bb87c211ec0b78a5505461be4517412f803e0f84015806f02ce06ec0f1812f08160e941c383fb1d2a1cfc838836706d23fbc66d81ed13c2024c3c38b9d11ce1432097c6f50e92207413f812f08422e0c82d8c091fde1c9c2c6822110061f6467b8cc9163e382c4f788a511221e1c59d88e911ee234c14581f5183d08866b6825716e6438c09087c4825f25d453d90d10e7e200c74a907106ce0da482d87d9044222740978b9c84ff1bd440e897d14e62a6413ec42118121f6474a8fef19b6163404989b511ee06640ca8383183e0d9c1b4878703d9095e5138d6d05e206120b6ca7102da29ea0f1c06f02ce007c552928f002e06d40dd815d00561bd440e81e3074a0e1c2518e951fde255449b825706ea0b7c3c291d3249a3de42ed852b09b21dd4101838884af01bc0b38aa502ba)) (q (ReplayFast.packedGroup 6 0x2a451486f91d2a2afc061801f00a63a541f08a5708f602dc54d925d182642fc33e80d7815a02c603587f1002d02b61f083031fb62d9462840a9803e295c024809907c229044c8805308f608340548a9b0b921be455f88b108662a9407940a9803e295c1b1801900a601e6321820d0e4222c2024c01f14ae014c23d80ad077a28a4024805b24f22a340038a6b1d2a00cc12180b3157d012600f8a57015a0ef4514805300022b3455c86430fa2001c55f8a6b08d6012405485dd02961b3403c40ad8502007c4c88a5700a61bd423d80190e92001c53580ad1452035c58a80e90b92416c92e8c131d2a434460d867d01be03bc3c28515016103be27481f9125204dc46b93d081bf12f428b8ed50c761b34087849d04f232e206bc01f015a28a452b8007003211ec74a80b7018709144078e8c816f007c535805308f61a9c49d806b24f22a349108345126a2afc3f88493002e052c18186cd16ca21a2059c3dd155502b60568121003e295c0038a6b00320a0402986f500b6497493c8a8d1d2a48841a2863b028e043c4078bc5197102b600f8a57000e0064029815124f202a65468a6b08f611ac5f786cd0dca00cc121814b157d01e63538fb710ca1fc43f981a680bf1b9c233886880a700c400f808b003e01e423d805f02463b4c02987e324e24afc60a8e290c7a28ec51188650dca2dd43738bd316ca077c245831310420242029c07902463b4c00f847b15624dd405b8053119e2a6a02fc01f00f20b3c140801f00f211ec02f80070fc649c495f8c151c5218f443280610dca1b9c2918b65062602443b7884903bd017e00c8079003e11ec5588007016e29ac91592711f6e06a443288cf17e6017c77c867d130101e600f8079005502660038a6a80f301e400f809906c6022a04cc01f00f23b4c23d809914a226147148ab10c7a28ec4328b470dce1b945b28de104e23bf43f18b750ee6149c5e981df0121026604c812108f602a460a801f027e48ac3d940a9824211ec3858c1500a7007c00c922b1f6e21943f980528133007c03c8c1526e901e600f80790117295c7a88c7480f300c400f828108f601e404583e1013226147148ab10c7a31d403086e70dca148c0a887e324e22c545b2905b01210266018808b07c201e400f8281024211ec04c92790e1601843f9831124e2014c18b8b150d262fca04cc47b02a2233c58a408b80f2048423d808b02a20892045c007039901e600f812108f611240188007016e116493886d518723edc24681a90f661fcc02f867d02f605f42b88ae109aa06ac2e086f080c349c443281c92456254c17a813880a71f0c16680410d5e13fc2b48d5b0b3501061639164806b007c5c1905b1c522ac431e91b90fc602440ad4031803e00ae287844710c9007e00f83b1005600d452c803114560ee41da8a4314fe0d6443b80df005600d452c801f006228ac1da8a7f0772290c55d8041151e2e1400f83b110ee0d6403b8a590766449400385bf14d9010652c801f14560ed415e8a7e806300d452c802b003e00c473e8a430082014c04e8a9d132a0ecc40e80070b92078c53640538f42474451c875d01ee09748ca4041806a0ecc55d8d8d006a007c0158a59006239f4521800100f2190c1d981fd000e29b40e984af055500c601a801f076200ac01880411ade014c04e8a9d14b226541d9881d000e17240b78a6c80a721dc10691ed0c86022c7a78159002e04042f2937f0a0d010600f83b10056010401a809d0f3e191c2768c9b041a0ccc127811b0006054c1198106808300ac43b803514b20ecc000838110b900d6015801f0762018409183bf06b221dc01a804103ee1e8405980531a3a117425c84b304160c645cf93ec806b007c1d8802b00c20efc43b812306b201dc01a8a170002294c59c8135205a2ff405486cd0dba1a9c82b82d10fe20ccc04c829f023d02a637a801f103a2e7c5258515068a2ba466e4061806a00ac37a801f103a0484030800f1b420f04054810b149614543c2834502ce1b947f781468153007c030800f07823684090803500561bd440e800114a604d403c8a4b0a2a0d140b386e5205a051a03cc64303ce1e9414886bd0ab101860908035072625b401586f5003e207401880a90f0e01e40568061149a0eac74a90ab0376437c5238f0312ba2e4c06186cd26a2292c28a908523a628444438ae7037e0a3420c836d24ea0fba061c035005621947c4824f222102b643b81211936292c056816680f300ac43b800100f202b636686dd0d4e3e3a03cc035000200ac090816701de292a01ac02b003e0d8c44d803110ee0d641d8803503ee071c029c46b1b3900d600f83bd06c6226c0188a25077a0e241d8887706c60d6403b81c70fa211ac5139125022d00c643b8359278e08343868d550bca1e84000864326fe4922015c01f00560ecc52c8ab3006a28ac1dc83b5148629fc01880fb153a03a4618403194b2007c00083b514fe0ecc0038a6d0062027201ac02b14b20ecc00f803500a639f40fe83b7148602b40554053806a00ac90d8ab300f22a3c0298ed3124229b40f0935a80a702740ec805280f300d40158ab3076601e47698a6d19362a7411f8ef480f30544029c263153900d6090802b24362acc52c89950766007c0008abb0e6e014c547877d0a2a24845f387f3018601e473e8a43006a001c53683a310d2) (q (ReplayFast.packedGroup 6 0x14205858f07260e941bd850f070e1e045a38865039211842518e9505ee2dd4456821b165d001e205806d13ba253463887ee800b006400f8001000a226c007896d14ae3a2c52687e31d2a1f841fe8866800b006401a806700621bd43f187f90f022d1c4328007084230247f7842f0b1a022c86680a90bea1d840024007968e1e04003800112ea29cc053d0ab01bd019e01886f5003e00044c88a7d15363a548688c090d3a17d466d8fef21c60bc44548185218100d600f800112da04645248a571d1629343f18b4708c21f84866817e800b2ff476f80051d790066018801f000200d42c7837b0a1e00645a3886508261b3436e86a70a6a109c03381aa806b007c01a8a570f9629547458001149200c45a3886508be1b345238f470d4e0394033c7f1016219d42b88fdb05a605d424e8d8f06c2090201ac60900621bd4000889b006a108403387e3181210bc2c6808b88421c9c9cb87f90f020cec05389b5067a4042033c001113600643a4801f1322019c40188650dba09f201ac01f0002022c113889b003200c453e80351d8614d2045c001113600643a4860900621bd400f828102a249e4003803508423024393842f0b1a2814230808b0fc61fe4053c33b136a077c42483670c362ff4775408b884210bc0338a8d1006281a01ac01f000200c453e8a5d04ae29c40b68fe90d4e0d1406b403181c200c40458035020e042a01ac0350115025e3f1805b867a016c76680a68117007c0454035803e000404b8031006a00640798ab114ee3b0c63a8c090d9a19f450140f38002025c00c801f24e2117461c86d51ee23d9c60485510cfa25ca01ac01f0242043401880f3006a148c080808b020f007c00080970fc604547f48d050fc229dc2fa8a9481e7007c04586090002025c00f812101e604040838fa90fc6045c4c28a771c5200cc19e8edf181240442c24117803e000461c86d504a63dc423c89e481e7000404b801f0032148c0798985156218f453b8e2914763a543f1833d1812404405340f38002007c61c80f318123dc2086c1210002025c00c801f0502041c2918151005600d600f808b0002007c01a810d18721a4c77c4035806a2a5208acc3913f23be2085c001003e2ac453e90331535041e080801f24f23ea40008345033a4e5c09c4101803e48ac0b38a8c81d310cc6a04001803e000456287f91d1a000452c801f064229b407483b31f6a010407dc6a90ad22a945544041a2c60104166826681ef1aa426640f38cfa3bfa074c00101c3007c07040b788ce260a02dc7e30096016c0c98853032a06644054083945241b42ff86dd0b962e3405b405b9fd2012c3f0805b110e322c4ae88670916020a02dc6e700b5030e3f1815a816f06a45b24099a156056a044d1a1011d016e779886880a72dbc4be4049a2e2127a000c0890092000400f840c80030124000801f06f6014c28784eb10ca3b0c7f481c907c20dec3c0847b00b50006024839300020e241de801f06f6070414080190f02014c37a847b0a1e21944338f0303923fa407788a906ea23cc498815101860e1c7fa85d680030004044c3e1003e01241bd878100a611ec287886510ce072436e8fe900b7090c0444001803e012420680490002026400f837b00a6016c1ba8be9068a3b0c7f48089816e0fea000c01f009209d4287800120f60dd2000c049003e0dec0008053013209d409d87c907f63b0c04440998092070404c801f06f6014c140805b01de0dd204cc04904ea1cdc1c98365003e0dec287884d00f31e04238862f10c9012604c80530092007c3e58a5500f231d476186e701d101e60298099003e114402487cb14aa01e452380f7024608340798ec30c86007c22886a701f61fc452587ad16ae353c3b540f392da03cc52640fb8d4e3bfa07bc96d050203bc525805b02a20d1c079ce9518ea1b9c28440ef8f020d14781813881330124761809881874db40af882681131a9c05887f101120b1204cc07901320ef41b180490762014c3e587db0186014c2358001144a2adc353814b041a02c436683490ed601040448a88813301e4024878100a6007c3fc819118ea1b9c372836308f6001c0e3805b10ce297c17a8b6480f3007c03c8f4700f201240298b47003e3a2c43281c90f96295404c80e98dca02de23d80ad154a4bf400b856902f6459203cc0491d8603a402480990032014c00f8b470ff21f2c3c083e10e921bd423d8079016e34143fc886503921e0406f81df10920da474a8b750345037e3f1854d01231fe443281c9122a11a4189936b012102de3f18781146e25a482d87e116ea037a03cc7f910ca0724366845d00f21a9c05b814b127626345458a2724523a545ba8e7719f903a602980490032030c04c40df914a228446f821b20e21d0c24182490709030e5a387f910ca07243e582810fc61e041f086f508f602dc58a8b83015223d448a815f08d21b9418290ab014d02de3fc886503921b3422e86a7029624ec5459229062604e2054c7e30fc2416c443409980320124029801f013225b408c8a471d162d1c500886508ba119c23286e516ea142452686a71276292c28a8be719fa1dcc3a1810f0eea09b494183ae8133012402986f508f61e0400387e3166e3fa43fc8b4710ca1b9c5b2848b0626186c3b988490a2a077c053404988f6007c52b804906c6290404c801907c2) (ReplayFast.packedGroup 6 0x11ec09e85ff25f24d845b78034819b0004746906d10c60f2c6c98b170af213fc64d8f290cfa214c20483e50b5e198c95f85a90199009600086a70416111408281b30c56072c01241378002007c0a388771f8605340a98b17026e1aa461186cd0dd21bac432870d002e1fcc1a88329064a0cb20a9c00110ee0f2c03e820b0d5a4f4c542870c829b00047e183cb1b261a9c58b84ff1ac6166c5cc862a828f00041e5801f16a611ec091813d1ade19240a3803f2202052c03d8445225e425c2b880f8829700040488b16807f000401f814a828f051c09d414b80022c5c1e580910ad2358c8c985991265051e4678084827b1e7c09a864b00aa261c000879f079645f458b8ced17c104ee54a8c7d187104de00083cb0f3e3a1c882875b04660204278917d179504d600083cb0f3e29d2091c0010796364c58b84ff0d5e326c79441198ae205ca08bc001079601ec2228ccb1d1246a2048c07f0ad244ba01ac00f006900e6007847b003e046453090d1007214b48204039822e046453090ab21a211ec22d8971007229ac5a387e3110e024201cc00114c242ac23d845b14ca2d4c01c8a3105c21be45688a69049e15043668fc31845046674a811902463b0c1458c9b14d5048e00086f5022e11ec29a86a714be4e0c28a83451432048c53587f9168e073c3b94123800220745a982cb1461046623d937918ea0c6c535411780021e1c3c08a3116a629aa03cc0011be2425a01cc00112e211ec3a4881d16a635b437c8a30803f00e400f840b038209d41d287371c2a231c13f86cd088e1fcc21b80790203000435380e50ae215a447691351c9e026a00fc039003e47ec5a391fb1312299c53c80d502024bd2087cb4716ee0354080cd1d00a30bbc2c68d6c803f00e43bd88930fce40b400f805100be25bc81e80d514e5014652e925114c2433466d8d82803f000401c877b0e6e2ff481687e71126007c03787d100be25744b788eb0836214c33e8199031e0654028938301aa286c09881110202212c31982c107e6088c5d441018e6e2134841822913c20fc43b688630c6d035622f90ca80a329dc0a690ca803f000430480390ef61cdc5fe902d0fce224c3f28a5d003e336c456896f12461094429867d0d320664808819514ca4e0c50c813710160a3c144875721d617ea01cc05104ea1cdc0e0840b007201e61c384a300eb2134841877b0e6e2ff41b690df276a3c0c0f68441061500e6000805104ea1dec39b81c117fa032c03a82ad0bfe1b748368e8d0c82213421b850f0bfa2d2c43b867d007101d602882750ef61cdc5fe80cb03823c0c02f88ad08160354287837b16ea01e4426908300e903563538877021610dc06a808c8197070402f8f0304ea1cdc2058377088e11f494f88650fe604042ff8d29109a420c28b80ca820300041e58099013e376c92a408b800219041a94051800211ec1e5805114ce26240458a97119e0be42fb8aad1d2a40f4781805f02b6142417087d915722b4455b8fc302024f4c040870d0dd207fa080c87715a215a43e0859b224a1c8c28286eb040a426456a408b80a2299c080800100662a2423d810f0c821b744c4886501161fcc91a8d8710ee3f0c79b91330071043e00786dd13122ab434188dc820300041e58d9300a211ec08786a70202045c08c8ab8823f19042fe411780021a9c3e58c75156e1b3407285710ad243b489a410188ba045c080410f801e26245338aad242630e43f9880d101e48d465788dd00be1a5c89682e11285042e00086a70fe21c341e593d301330004357810c80a31dec3f3889302161f6c81680510132112c92e903d02b50266000877b0fce40b4037809904e61b7c1e580e110ee3f0c1ac83570976043c08ad03d00be25ba087c2730ef61f9439b87e70fa22ff48168a3700be23944ae8187083623ac04088530ad2063c2cd87c109ae1fcc7ac830b0581026654a91b901310146000877b112609cc39b87e700de1b7c5fe902d0796014435393830fe2045c08c84fd00be239420d885303320654098810f02220ebc08a92fd0ad2027a08cc0010dbe1a9c3f883cb01c24f4c1a88569002e1bac0724051800209cc39b877b17fa40b43f287db0796017c47288ad12aa106c44c893710a6176c33e8199032a045c0288a871e763ca2028c0010a462bd45118131026e043c0888051075e0a0408a411788ba1c342ae8868822b09b46748ccd04322782085c47b08b225c440e87370ef61f943e887e714d240b45fe810b022a494404c8a60822b00041e5847b049a286412286a70fe21c349e9810d8ad224cc7118398821725c45329379172232bc18f8b64820f003c82084c9207d040668e8ab681e70d64070c0011f8621dc1e580770dbe037e892884081af299420e8a5d14262c02061d20f25e902a6000825b04a244cc1af408b9402022c2088b7708be121c244868f0d1a0bbc44389e8811700041398a790bfa2ae2033c89314ca299c50c8cbd0fca1f9c65b90e703e2284c45482ea806b1a0c4cf40318fa22f94557401f88b225c4533881d045900664ba8a7914ba29dc3bd8be4801f0dc40004005a19a030a000c005001e2a7400283b3000229fc00f8ac50ff229644ca80a9272e262c7f4895c801f001400f8ac50ff210b401880010806007c00088651d1a1b343538535035619d46a892630e55001600f80010032))))) (q (q (q (ReplayFast.packedGroup 6 0x1e40c741af831e2cac0d741bb835e1c2c4c241b5822e378a0d9c001231e39b42dd862a831f25f40c7403b8d1200ea0d8c1090e31063e0c78a60835f00d45328a011561069e00083d722fa0e540bd825104b618320c7ca0115350616000913304ee02020c0c877040a1bac56a4163830200020b0c00114c21a2482082b9188103565c08000817f00047449253212e1eb412c91d1013502de00081030c8a3b5a032c99107562a6a031c3870bf22cba011cc9b0279007e31584f71f4d004e1d58a1e800b008c002841309d6004c002802304fd004e00280230826070400f801300020e1c40e83a500a207143c38d1d1e0638544638b9707f61fcc57687c1088e15a436a805f00e60dd416f850123a61c446b180bb15cd01465a98000802700140118413074a070400f8001103a2d4c0e287871e0638545cb8c9b088e0dd416f86d500be06043888388800b004c0028023003e1d24028806308be2d1c4c8818e80c725c45358b470fc21f8c230833a80a329744ba8a0114f900e619b82f10531004e0028023003e004c01c805100c6007c0118005002600e40328051800229744ba8a7b09860a8c3c38191146500e60008013000a007c5a9803900a2018e22f80d516ee2fec68e80b71e060bbc2c6913080a300144b88a6914621e1c3ec87d7203a0cea01cc01f193600e2009c81d000a008c00f87490f5e018c009806508be104406a904116ee25f40284065800a25c453086890bf2214c211842517f64f247f7833b11461e542c588cb017e058a009ca5d12ea29cc26185f910a6106420d8d6d0f2a2fec05b8f0302c20f9c00988ac80c7007c3d7881d000a1d2464d8bfb00724f247f78955129a0bb40c7806300ca1faa01cc0050046095a002c0390046007c3a481851a0a0674002818f034d06a600087770f0e1e0498e41a7a07a29f45a387e10fc6068e7f489b8800b29749288a6b1fde00120cecef9258d0616000801f004600e42018f670d9a061429a86a70302039433a8d5103274a143984185a4561fe4869410f95a20ba40404039800200e434f80390f0e1ddc0c98023003e01cc0628a331462497c46340c596be000201cc001032600e440e8023003e1d24682810f16a601cc0c28121033a063c7818a7114e63a5402f851523a63de48558ae7012622a444e80c7018a23c420c8339034308ac1f9419d8dea008c52e854124a2298466d8fef219a1b946c1816b91464584871410f8072008c00f8749021e200c6198d1d258e0c4c8558cc880e700042f6879f01ee1d6c882875d09e2020412c80f9101205ac00b915500e5043e9898a6914f62634087419380460edc00f800121a61fcc40192a316a61f0c3e082a123ca1e7c7874191a7e2214a01cc00100721a9c9c1801f0a6a20745a98023003e1d240bc8185a57e1bd40c28f03031e28cc50d8a711d2a017c28a8710831f117c08741858dea29745188a1914be336c7f7804b0a2a033674a8a108073007c01183b721a61fcc40180f12545008e0118039019a0536761837a825f320c1bb40cd804600e400f80cd025e0564156412f870e0ddc6f38212819b007c008802300720ddc368801f193617fc21440398002008c0e0801f0072143c1bd8781019a21945a386cd08ba11941e5844709462e344d58b7511fa05341fd80a3025e45f458b925506ea082c8fc92b3046e03bc1c4832f12bd053639f83e9165d04be00080f722fa2c5c84b86ad034219d2066c039003e05bc011802b0073000400f8023004a03347e1815902a60dd458b84a3007103360008b53027a04ba03cd041081201e201cc6a920b900960a681228047009406680230072007c0b78d0514020be454d416f80020f2c6c98b17028f13fc03f8059028d028e354807d0145009600080cd0046007c1e5802502de01f403d84450d5a47e484b91010307205c07c81830ae224ca0c1c3f51f6d05ee0008571161d05be000801f0072008c0668025162e15e4354816f1a0a05cc051c0910ad24bf405186e92192067a0b9d27906220e7c453928d0fc640f45b989b882df00042f384fb01ee1aa40128d630b3615842b285210526151c3bb80bb06223edc94684671a0a1b940b78a41157e3d640f6416f8f96142454c4025800214d40128b1702bf13fc0a3c0011bc6085c3b140cd804611ec0668e8d1c521c2c75f8034819b000401183bb0072007c1e58117162e03346828137012215a43e08d632326359c6be8599250e067a09bcfb724561f2c6428aae819b000427f86af1e52028600084ff0d5e18ac3118ad91ac6150c11c809a804700e400f8137019a051c00080cd10ee2d4c1e58fc302b202840bc80228143000403e807b041611140d74023800203340ac8fc3079621dc58b80a10b32308c36688650fe620ec3ac8399072a0364011903f0242059c54140a180022c5c68280cd02b23f0c5a987491ac60284227815f0cfa0a8a0afc5ff1846166c366855310ca197c3448c7c814315e440e87af014219f418740a180023f0c1e58c230b36159c2de870d0ca202840218b2482b300047e183cb16a61e7c09a805502b201f42228be127a613c4386851b0a950566000879f19e62c5a0a3c01f0023000443b83cb1f86364c58b84ff0d72358c315859b0136157c3b1870d072212d42598205002103368368e8d10c603340a34157993605e20a3c00116a6) (ReplayFast.packedGroup 6 0x6843b8412b80021e7c2f68647046601cc882932301021b3447d411f9a0a001474a811f0782336c7f78a37147a2574855804c823f3a5452e8a7914e61f9c781805f0fca42ac6d24115878228da086c001020616bc99e82ff232902f60008019004e001414080bd074a0f0c1c480af0e9e01441c3837505be09d491e8e95068a461c39b8008817b009c00280bd021a04543bd8051018504560288d05000a047c1e18a5d14f229cc3f38114823f341450d8a25143e1f9c08f410d800202f41408019004e2074090874f00a248f4682810d1fde04ac54b8a8916e6053a095cfef0e6e2ff4095814f8dea336c0de412b8fce3414541811fa156336c4b7410d94e2003c52e8a7914e61cdc59187e50fce40f49e7896f16a226e4006821d10d2070c50640bd800200640138005015e2d4c05e80d78ef6030e51283c314f102f60008005004e00640578b53017a224c1c583c314ba09cc53c40bd800200141d88b53015e0a043538021010e1bd440e8005017a0f0c7f78a1900be079205ec6f5103a001452e8a7914363c0c02f87d11d2a145483d8a11063a1fcc09593150201008600080af0c820d4c6e2827904a201641aa82ae8033009c0028019004201be1d283c1038900860138019003e0082033c7c10f860a842b4856f0bde4792010c005056229dc4678a72803f000400284c50762040c2d7933d05fe14941438ccb004202dc8c98d6f003e053a010c001000a13142d7933d0a4a103c08183b1139e00842814019804e00641bb841317210066013806f000202f4013800516a600fc91e874d00320f0c1f6403f8002224c033803f235e16ba05ec027017a01be03780510ef6030a037c001004e01bc5a980c280df341439b87e70fca32f45fe80d700de2a548dc807480cf001400c83c300ce076451140bd8002009c0028b5300ee00641e18a191b9e288a03bc00109b616bc99e840f0a4a096c4928080804f00141d88027021a0e241e281c5023e02f4000835910ee01dc7e180df0119047e0138005021a0e241e281c5173e02f2065c11f000102f60008027000a04341c483c5038a2d4c13a8737081611ec40e8377196e032c05e8386819700040138377000a04341c483c5038a2d4c65b80ca821b009c00283b1038204341ba8159006602e20acc027000a0ec40e0810d02a704840ee410d80020484205881d026a09d439b810d049a4d4427680b9070e128c366867d121e003c4268c4116660db41b5888c821b09d439b840b08f60ddc0188387196e02f622380bd172100c600086450a91009e0a98031103a00140ac80270bfe07ec1e286dd138d009e0fb803102b200140a98027002204340d34159800a00c40fb805502a6009c40e83b102b245440fc889300260f1451e8273146107e60008fc30c8207e489986b908864f4c92a90970e1a09543109393013507e6000887720ae022c0108d810e2e45f4934909683ef00040138153024209340fb81f883f734141d5843e83f320740238a830dba059a0fbc153004e00c42768135041a21dc5f686cd000a0ec414281f30b264a820f9c001049a45f49e9859f0e1a03fc5828ceb0739054e0008031004e00141d88fc302a607cc0fb819f01c22c5c92486a90fe6317c61141f7800a00441d880b9021614a20f9c0050762009c0ac81a5033e03820d3ca3d078a28920cfc0010172054c43b835106ae05ec568808115aa060425280170ac247040cf41a580021a9c320808b0c46189c27c9268817300047e18877041a47b40bd87310d522b448be8357017105ee374837c821b1dec145889304e500c60008b5306b20384013c47b000a00c4013810d004606e4091c70b006a0f144b4410da2a2224c01a803f955a09cc5324027800200c45a98359050211ec0138aad14ca261439b877b0bfe1b7442688691d2a420c1b6846708ca083a013c027006a1ddc44940318002069c23d8005076200c4091803f039e440409e810d078a171209ec00102961114701839702f603e201fc1a70062048c09e86491ade11ec090803f010a043636a87b310ca1a4c63e4031834e11ec0029151112606940e7803108b607641e28be5147900c600281a7034a073c8a8889307620594357810d24d6076401883c514790436086800082cb00046c9917d24aa0204675835702ca2c1436f41a5834e454444981df034a46e454a8aad14ca437c81e81e78fce25ba0d2c1a722a2077c449800507621b7c0d2807f0ad21f0458391250af6046c1d641a5800245f40d28571072a209496041a5800245f40d241df800200142d7933d22fa33ac5838284834f000400283b116a6069c5568a65130a1dec3f3805f12de40f454a81df0315069e0008b5303c200141d881a70dbe15a403f8359160e388c2bd82ae834f00045a986df00022d4c29b81a6834b11ec0d28933072d0696007867d068606941b988dc8317000404f86af03c6193c0c58f2883c7000404f86af06b21e9427c862b0c46078c1c8838d055e14e413c809b0aca13520f1c001013e1abc27c862b1622159449941e1801e0a0423d800502420f1c481890b11aa077c22d8d311ec607cc5d08f031151077e00080450b5e4cf404f844304a21abc79486df1eaa44ba0eccd311ec6259416d8a2483a71e7c67641cf94760f1451141cd8bc6204441f41c7a156063a024d3c90091063e2fb815a80f3)) (q (ReplayFast.packedGroup 6 0x148c140881d0242011c0294091812204dc0a38005022e02320a3c74f000104de0a9813580020ddc01884db070e048e1d2881d0421024604880050dbe045e000814502ba2b4400e80b10ad2386a03fc00102ba01fa048c0050122045603b86de817b00041288ad680ef00140ae900900ee01e2059d23d112629cc54b8a83152a34843f387e5279e439c65e88e50143284c2dc40918002040c2d78eb1211a050c357862b125613cc0be407f85aa3c54583908c80f71dec9074079800a0574200845d08ee21a400b86cd047901de000800508124234429862500c319f41fc405394e625f454b8a950daa08b443487e50902118c23088ab0e0900c600083d9000a10c4018839701b24cfc6b88061070e014c03b807880a7000403080051ae20e1c01883d908620e5c06c933f00a601de7f585a080c30004002843100624cfc7f5800100ee018203cc00107b200142188031072e382407a90ff00f20834354806b0ad6124c00b85b1200101e60008061800a10c4018933f00c101de000803107b20014218839701b24cfc6b8847b024220740298feb017a40fc4be40538062001409a80011c120f64218839721fe01fc07a84f50aca13541338b270a3d00c6000800500623fac0294061877600041ec843108d612cc3db8266806301840188001008a0dd413a850f20f501860008031008a00146b88b1508f6048403080650d1217e400283e10fb618444c48a8909c21f8c08340618dbe001405980538002001423d8d7100ea00c600080051ae211ec1f0803100a63fac251844710d22e340e8405f80020014218826a80a70004002803107b210c423586df01d233d41328394806300040028d71008a10c41ec82fd162a20740908153008e46ec0ae86de804f0644000401f8ef62a5a00cc611005a0eaa002c005004e00c400f805f0032014c03787f918ea341437386e50a121f843f1886707fa297202fc11514e5014e53e83c11481007e013801f00630004013803100be014c5a68e89081e06b484880610a0232b2030c0011702014a02fc001000a009c01883b100a6097c5a68b811d122b6c0828057013639bc1434053800a009c0188019007f139c1e184fc806300040138019006200fc12f8b4d170203643b184d725a606747b386190c2a1b3433e85f9035500fe02f803180020484013801905ca02bc376878d03ba00fc03b4027800201e4018800500c2048c08b80530762024488080190142009c68287e3207a1f84500807b0146068c9464123946e0f1450f407b80022c5c8be807b0d5a060c84b4117800a28641e28a3080a7000400283b100320184018809100f244041dd8117039e009c23d81af0442052c029813680f3006403c809101de00ac2c086dd0146048c04640a5952a46f461c4079812203bc052803100f2006400283b1028e34140918a0102c1048e2f38122828f024407780a5006201e42f381210032264454d83ab0247028c354831118be1512077c001162e01ec96040a580020244018847b00320eec08b8b1700fe15e40778d05014a088409b8a0115c902960308019014a16741ae8019077600c400283b11a0a49c422e84b30812214c3f1841d08ce26e42848f63152903be54d88cf1561028651483c514810246018805f803211642258d0500bd01d6224844b0daa233c2c04031800200141d88d9300ea2c5c0188019028d00c60008075000a0ec403080311b262c5c27f802708f6073c04881230d5e3ca2048c00100ea00140308031039e0ec46c98b17004e11ec09180a080eb018400280310032009c76883c51dcd00c6000801900c200141d880311ade024403a83bb0f5a06d2048c001041a31ca03ac0190056048400c847b00c206ec0ef406180020a0400c807500c207041bd80ef17020dd2030c001012201d4744917d00c20c2403cc579003201e40518d0502e62cb2048c00100ea3a248be8445003205440af40758032116456680910896224c02fc5f700be09d439b807480bf42ac566889316e6017c28481e71571039600087f10ade1ab435481b103a902460008019013e018435c80050762364c03f80590f4e1164048805708aa2dc426782bb0066000404f86b90ad2039442d817b0e2a3f8a048c001001e0a0423d8121015e0f1c225890b16e6017c781809280c300040a7801907760a0423d80050762056493c81a11d12045c8be815f220201842878311035e02420d0c00f0002053c0ac801924f2015c140847b08921e9c22a889300c2193c36a850f11ba233c33e844b16e2027a0acc00102b23a24184917c82b3003c000801908f62b34224889302b21b547db858111ba233c33e844b013e13e42b4833482b31b4401a8580829f000400c804524f20484140814f1d120b9420481dd00c238a48358ef8829f000400c8045024211ec22481dd0e16078207fc001041a4f4c040899301fe2312095c0010b2e1654794411f9f02000205ec3ab006a2a52013c1c5078a0e2200cc027000a006405e84c5021a01bc0008005098a0ec408f812b0eee05e474391050466020407f8209118a074c7d3412b800a131408f8121103a341474a815907823fbc51b814f075604ac51a4159800a3a5468284c5023e048437a881d14ba29cc5198f0300be0eac2fb90ab0126228c4ae88f1119604ac538851523a642145088ae7037e221c146836d0832) (q (ReplayFast.packedGroup 6 0x60c0298065035e11340c64065803600c409080af042e0772029c00500360484050809103b9006e00d8047803206a4566401b80fa006c76180190242019200dc005008e092c029801b003200c43548403021a191c27d85e70002166c39585650cde03d406d407d808e058c00d4053808e006400280530452057c06a821103c21d8c06c84d709ea4b4c07a8cbb16f2229a023c0e300fa006415d8005008e1b7408188650fe6362c04281ae81c7006c01880190142112c68285f71cd22dcc8668cdb014a1f8c9cb8d82814b038c55c407d8032006c0578cdf057601f4023c01919be048436e8c75008d01f600d800500fa19f43548ad11882070406c822280fb02f4058812520120b4c33787c6804f1e049c2401b822a0064090802700360194746881f21ed009e00c8031022a49c46828a7715622a5423087e3038d006e0188019022a021400282050496009c00d807d09ea13ec6b786490f5a3eec0dd80f480370064018800524e21174102802704960454000813f014a31b400d413f810a33a457283af13c63e9a013c115003200140ff824b02be009c09f87cb0ec6330c27a80bd01e9081600c8031022a112c2248c6d1cd1045610484090442045412a80050412060c00c80b70f5a081212ac0191682112208ac0050412070408186af012218ac27f81148443001410481c10812081c081801902be088415d8ae310a619f4341862b0ad213cc4d740019ac60002129c4bb000109465818000849f3a24000424d96220002125c49500010926125800081fb03f4000424787c60002121c353000104ce0998000801f003c46e423f9f86000211ecfeb000108e6126800084573894000422985ca0002113d18f0001089658b800084473a9c00042219d62000210fd0010001087612380008437425c00041cb8396000210cc7b50001085e26d8000842343fc00040af815e0002107c4530001083692980008417441400042098b5e000207cc0f90001026e04d8000840f4cf400040f581ea0002102cde30001027e04f8000840712a40004045808a0002100cd79000107fe5a6800083fb003c2154145828a00020fdc2a9000107de794800083cb32b400041e19d5e00020efd2610001076692a800083ab45f400041d1a30200020e7d1010001070e00789fe8383423400041bf9ba200020ded08f000106ee7438000836b003c1b741b19b2600020d7c9cf000106b65b18000834f2f5c00041a387960002082c1050001040e081800083432bac000419d872a00020cdc39b000106561ce800083230e5c0004185887200020c1c43b000105ce218800082db0e44000416b84c200020b0c2590001057e12f800082a70944000411d87ae0002060c3cd000102161e7800080a70f6c00040198032021406082ac8033000408e8085000a0064029808d01f6125208ec005003202140298152810b030400c805102f2021406080190002001440e812103f616bc204901f01f90216060801900a20214086c001014200c468286f50242001424a80fb02a2043443392ef24be43341e088f9101e063a086c11d0782118c2308d0502b243340864159950631f492d8be682a300141f0816c810b00040608005003201446b78031079e125403e815102aa19247dd808502ba4024583815907ee01e2042c13b18da02120acc00100fe05742b480f5080200741c8870882ab000424a85af0d5e03f20a8c03102423d940b38a70829f00049479105239d04de3c38a3682472b44141410d96e605ac0c740c18032014c00240b38f0e28ea029c0010466125200cc0190166014c0a9838706ea129c13a8031074a048406093c9097e2dcc83686dd1f8211847658ae681830e1c01883a509462c34772812280a70064059803104ea014c03781c5052e030408641238dea102c002867d05060fec3e987d5083d0306291838700620e94090800507c2128c7f78737171a437c45488ad276a213444a804f0182048c7e080c715cd03060078387081614ec62680c109be2514457821f0529048e7f7895d11fe23ac37a800507c219f43518283033606541fd8437091e3d6458d894e821b0064059838706ee00c409140b38002014c08180b31ade043432180a100020f3c4d48154821b00640a980b3800a02cc00080050122040c00c805306ee1b441e7847d21ca273a050c0010d4e4e0a00cc01900a62074050810d22a200c409081350bbe0eac429906d14e62a5c2118463084a25ba09ac68909861a344be8a37152e1f9c815833a8167000499e85af05fe10ec0c240a1800a006436f815d04061ba411e4019806220740908019014202cc0298019022b0004081933d0b5e33ac20488530cfa1b7c361862a814304540298001020600141e789cf00fe1b7a00cc053026a207409b803b006204848a88019014104de00080050b5e1024846901f04ed04d60028091022904ae4678a768143224c5398a37152e2a54873902b0fce1f94050896e81230004081864515ea18a435986af09de0204250825502fa1d12029c09100a604ac09a8001015e0e1c2fc86dd085104d6000874f0257014c09081dd026a014e048805302560004057881d024207ea095c14700a7014c01883b701222074090812b016700ec00c80b282570004002933d0b5e1024846812b10a61a0c15387f3060100662fc801880a70004048803109b6) (ReplayFast.packedGroup 6 0x141f08127086e30cc5fe8cf71a3a174c0e488eb00ba1f547ac89dd061a275c073894f1626194c309405d801a006c01683a5009e125c5fe83fb1c5a33dc68e81c90126239c09385d311fa30cc21b850d00c60b72027c00d00320e2413a801b070e00b41d283c3009e0dec1d2840b0b021cdc4db8bfd09d6134c0f580e70c6a04c2027c00d00360e1c01683a504ea013c0028031172a17e49e487af0e6e32f45fe8955109a24bc00283e120da06dc7e0403182460614018404f903a003400d8387005a0e941bb8275197a0252016c47b001a013c01683fb001a09d439b800507c20172027c00d04ea1cdc00283e10b02143c275876d039216ac65e8b64805b006c0168877009d00de43b806502e6047401b404f800a05cc034804e806305743df8122805b1ebc006801b070e0ddc109805e8037003413a801b005a0dec2878403136e2194366844705be190436e8019000a1a9c03581410c4d00b6006802d00360532016c00d00360014018802d02e61a9c02c806b045605f42b580b500ca005a018c00502e600641dd84eb08ba087c0d08c37096e12d408e87b68037006c018800d086e3a32034c46b048d00c6006801b092e0fec13a800507c210dc43291f3197a049c5fe8d1d039207a200dc01b001a1ebc13a800507c21cdc01783a5197a2ff49e48fad12ba228c49888fd006207142ff86dd20da3f0442680c7036a2f1c4f9823b0afa11fa018c01b103a00140a2803122660ab436e90e5011500c600c83770da2144c2918556805f00bc0184059864605ec33a40538806064a027c019000a46ec13381a3021233ac0ca403f8fe21e0c058401b800a006c036400d801a1b7a009c00507c20622006c00d0032004c27e87af00a6139c005c5cb0bfe00141f0906d1f821b746948b8d08c204445b6800b13e623f42ad80690d1a22ea006c019002600344498059089600fc26284e7009e1bd400c84fd001a224c8558fef00de1f9c0c7403f8026016423d8075000a019401f867d01610166009800d003213f4002802d09ce336c44984c5009e1a9c05882d306061bd474a88a900de1f943f3805912b62272037ce95147a2ae46c3809680b31bd4304801909fa00143f287e70fb626d4064818703d6432c0cc845d10160ffc267818500b1013e273801909fa1124023c1f121ce438c5d08fef01d9004e3d7800d0032013c03785ff0026011c4be8a1f152e28dc23d87e5026a3dca023c019000a0f840098a1f152e34845fe804680df00140ae806f05062b440c287be80df01dc027c00500a60034036801900de013c4498055010e214c1798409084a020c03e9133059a0902041c019010a020c2c5858722d1021e0028053001a01b400c806f009e224c02a867d0d1a01f4042cfef06761f9c0198a8881074f244b7407d8c8217b41218d8b224a20ac2a7406f809e224c002806f10a610242b6406f8d061a3c5568cdb03cd01b60a1815d038210142008ceb07420672029c00d00630014016c17304ce33ac10640138bf21a2400283e100a6214c3088425084600b481f858b00da224449788cb20321304044400d8dbe00c4006844b007e1a24009403f889642ac2fb8893000a0f84429857f03860bcc66d8b8d07fa063c7b480a48027001405e80c10cfa1a4c09284490d9a02c4627847504f633ba006c06f0062224c3d78281103a00fc0418019112600141f0804f0bfe1a2481f904100264334211861101ba162c3cd8d6d00da2244006924d1faa24bc465808f0b5601f2041c031000a045c03b403f8032287c539803f152d01f62ad85d880df1b7c0028065003200c458a847b00a6017c03a80b102f62b44072849301d100de1ac8269006d019623682d3043d014e2fc8689000a0f84429861105e600b42c58106807b030405e821d03220494082824d1a8a020427985671b0a1354378808b0a3d00be002811d0362083c0b9801908d646ec00a802f053612cc2588c370e5202a2018c0310fb6207436f8005222a3b0c63a84490d9a1a9c058812502a61cba018c281003200141f08031007a28a44c88ab9010600fe1e1822c807b00c436f8019000a051401e83b1007e030c3f28737009e0f0c4b286dd02ce021c01084cb144500f6018803f009e224c36f8005028a1ebc0608281045a17fc36e8033007a2a245568021a2660082027c019000a0f8450d8a7917f6011e65e8244807f1b7c0028145003205cc08e83590456027c099824d09e6159c6e184d519b246ec0708f8a80631b7c1408019000a006c55c8031007e26441168a7c806305cc08e822b013e080c09986af049a2b9493f81ef09e6361200dc0050032045c0a2814302ba070404f80810802041435982148033011c00d8019029a006c0278053070e0014125801906f600c41d28065038a4e5c5b98cdb12aa24dc00d857900320dec01883a5000a143c2c08edf088e1b5407d85d70a46109a032c01b009e014c1c3815f03fe1d8c06c84a31c4d014e00c801b06f600140b1820902aa02dc1bb80fd06ea1b3c33e8c62809f006c00c82bb00a60e1c13a837b00620e94205812100ca01bc0e2833d272e128c5b98cdb115a22a444c8b0b1dca138c3aa804f0699019600d80190576014c1c3827506f600c41d2840b0502128c5b98cdb272e22b44548b3b16163b943a5884d0a1e14340b44053800a021401881030412)))) (q (q (ReplayFast.packedGroup 6 0xedc100808106b60a8408f8d551325007e0028007026e05e4005867d0d2602cc0188021003e066c0e5895103a605f200fc5ed003201540038777000a07040c2801f25da05840e991270e261272010c019000a042402c816d003d007600e800a803f001c3bb8005030a060c0a4401d800e1ddc062401b801a0172008c1cb033605f40b58326801b002c0038777018a055c013400b803a003400380110016007c45e8acd00421b7c00c92bf000e00143d780310d120eac78590410036162c3a882f31ad9008600c801d001a004495f80070016007c45e807b0dbe214c3d782f321a2313485587511ad90076008800b00b90046003877b04e9002e00586de801b001c00c80d68017001c5669151247a00bc00281450eee030405e8021076e002c0ef8191020a026c04084ef1b86159c2f4859b108a1874152854e8017001c3bb8005038213e42f4883b224a002c04d804302ed002e00281c10812159c80f859a800f002c00c838900220e1c0068749000a0f8402e83a51fde00741bd850f0b0213ac22e802307f6126c24c873f0f9e16ac2e988eb11fa0c3472087bd000e131c00d8c20804700142238ec300910076005800d0022007421b8e8d00160034008805d074a0e1c00c8389003a0fec68e84631fde1cfc5fe809311ce33dc49a85d311fa142c619843708160b74251808d08fa0a047ac879f0bda07b42a380dd1c4d007640e805d074a3fbc0028051003a00c474682ad0fe61e7c2f6814e803b0e1c04a837680230044005837b1d860074008800b001a008c29a84268047002c23e801d8016004428780051d1a2194019844680230044005800d00a2071400c83890816326c16f86dd13d90046002800d0022002c0318c9b01190046006800b0022143c00e816f025d0076008800b001a00140b9802b034a02fa008c01d00160034002846b002204bc3f98251086d0076012800c8017008c005800d00320174262801d005a100c006824f081207fc00c81e501aa19342db803b10a500b6006801900a2131200ec01900ba13140ff800502120ec40af81bd00a2007418e92bd0f960f0c514401d8ad234ec00e40238016003401183b1001a006400284c502be2ed40de4023800a0ec400c8173035a069c23591bb04ce00b400a8c3b0461004e01180131531008e1bf8e0a80271a2482080cf1e15002e009800b00462e0c304928d16e6434402e92bd00c20ff43f18abe807303ec01f847508ee2a9400b4023801a013c0058b83002600141f0802317f61a24820903f20da3c2c17981970b160ff40fe40239706008c8668fef00721f843f187f902fe2d1a01ccfef219a00145c18039031e03ec17081c1010205d47ca82ee80472e0c00283e11ee229f44338c39014d002e009800b1a0e003400c80051f6e0c443668e8d0046019435385350cea06ac6a88052804705cc0df821b041a08948dd816101a61abc2b281aa8017003402780050f5e004c00c8023153625f450f8a73168e011c005845d152a012607d803f838210041ff817525ad008e009800d009e008c3d78019000a3fbc95f803f00663d7c02d87e30091016e00c800b145100fe00c92bf1fde0034938846300721f8c3fc8c75007e011c7f4805f00b628ea02fc28101aa04e44a9403f803230e45114039803228a40238ab0806703ec35381c1007d008e0028a7d1ee22d1c7618fe910ca07247b280ad0d4e02c2009c0230066004c5c1800507c2017c01c80619c5a433439f8d1d17fa118c7804039a19a00645c1800d0e92289c7f78e950bee434486f815b1152438c48f8051147e147401c812d025218548c3851709d1017e0758a7a80971a243cf8dfd1e15008e0198b8300464334025868920822fec9e48f0b05e63fbc454858b1139012e002928f00f210240e0806110a5008e0198b8300262074006805f004601cc09540338026003400c80050066012c4be8a7318fa496c54c81591fde30cc49a8e950276336c7468b750f3e0864136850b0bda255402a8a370a9624bc4a284f1184202ec15b8161046901965dd806500d5012e00680510066004c40e801900de019437a8c9b02a201c495f8f5f1fde38fc034804a80cb00645dd8e8d00ca019c739406f801a01440198013103a006403786f519360544038800507c23fbc71f804b19ee1cfc61989351a3a200c5fe826f0ba623ac47e87d90a2e0afc610404b9516012c28a8345019901c65139211143901be5dd806b80d6006495f800507c23fbc0238aaf1ce6336c74a873f18662dd404989550fb223c4497866880d70064513929f144501a67f78cc880cf1a0c6694065944e379c51140338026003401980510032001450f8a731fde3a540328031076e2a544fb8066806700340098019000a326c95f805f00c62fec7f7803300cb00141f08e8d20da3f042ff86dd0fe6044464f89f2806700640198a1c80c705740188143076e03c410084772249017e0068051003200145198a1b14e2095c28a80311eca27b2009c0130c120176002817300320c1c10d402380324afc00283e10d1217e482083ab1e164ebc2c581c280270014006847b035a017400980250022008c0dc8019257e00d202ec00d009f00140d6802d800a01940b98019041a068c23591bb045e00541d7401b8bf201c2006c00d005a0e9400d838700320e2402783fb1c5a09d43e984970816) (ReplayFast.packedGroup 5 0x27400587f30012004c00289d28017002400187c10ad2068c09e80ef039d002601280038012000c7468005157629fc003880d101e0034429842500150036003868f0017001c005804d19b62572004c0050012000c53f800d0023027400280310ae900360028009001a01b404e400d800a002455d80c103f600640a185bb0286070401e4009800a000c53f8a6d08be41b40028009148600340018a7f14da003c55d801500222a7200ac00514fe29b4268800700161f9481587e70d3a221c70a86e70dca2572004c005000e000c00d8009003a003453f8a6d001e3854366802100ae193400a867d16ed005606087f1035619d42b89285002a36ec00f912b002d008600280210cfa1342010c7a50bda1fc40d586750ae2005400f918b002d007e06081d703b622fa00ec007000a2a7453f933514d90026002801b153a00340018a7f14da00142fb812105022aec0a38a8f0efa145474a8e150dce001455d8737001218ea00dc005000629fc536845f20da00140018a7f14da003c00680119c2a1b347568100801b000c0028aee8007004443b8003001a006c0b981a308d608f413391bb096612d467581090491003600280370139000e0028011001a29b400d8a9d003a290c36e8c59151e003c00180050dba2aec3bf8a9d0bf228ac487801f0c6e14648158fc11eb21dd200fc005000e002c36e8abb0d1217e4406880f1f82184408984e50a662cca001c5ed10ee4a4400181a3003e4494408811b08e603fc1d785930af61f1a00fc1a303e6164c3e0401d802203cc003401b802200342ff86dd0036001411c8055034607e4550401b801a004400280cb13350046006847b002100660028d8d000d00460028007001600d4559400d800a0044006809d0027068c05c823f10ee094c0c0819f01bd0046002800d03ea0034002810b013900360028ab3001a003c0ae90770341003e002809c801b001c0058005156611ec0068a9d0d26486c007400d800a001c0d18ab3001a0044490809902c9004600281a303a2075404c8920801b068c04f86af001a062c0028abb151e1df439b820703ee08dc961400d834601140f1400b800a2652003c3b3000b002c0038005001a1e043c3878506f6071410c8374801b003400581a9000d003600d800d00161d24003881d003a05e409b892d002217e434480190c26214c0148425002500660038777000a082c11981d3251e1d741ad81c1010205840e68171002e11dc20040118036001c00e800d02f2002c00f8021000a001c09b81790016214c20481d30022001c3bb8019000a0364084861912a227aa010c005000e1ddc105815d00fe00c411981d3251e)) (q (ReplayFast.packedGroup 3 0x57c0d681d901460342005c0031d8600040038005085a002429a8fb501ee07540d1821b044a03bc0ec8041039e388c2b880f88013000c00280d0800700040028ac48003000c000800b00120014003804b1539002e00280031936266c0004009800a266a000c00500020024005801114fd002e002809d086a0002004c005013a000c000802500c500060028a6d001229fc7568007000a29b40048a7f0016003c001841101561f04576856900e64b4c70a822700021b34087400b800a29b40048a7f118e001400480030fe648dc02887c11936290c2b48a8f03661e2428a84d70016028464c8a2a80170edc0784009800a) (q (ReplayFast.packedGroup 1 0x46d2005c0031d86001400080071f6a00040028003085a002c00687ad041606ec60a8ab315a231d436681250cea06ac08c814a801b00040018005085a) (ReplayFast.packedGroup 0 0x20014003800300121fe40058fb5001a3a3401c400d800a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463184 : (runProg 6 (evenMask 217) (s2463184,get4 s2463184 0) p2463184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h44 h51 h54 h58 h59 h61 h63 h64 h91 h122 h123 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2463184 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z2815 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z4001,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),(R u57 (R u43 Z2078 43) 57)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z4100,Z951,Z951⟩,Z1593,Z2331⟩,⟨⟨Z460,Z3560,Z460,Z460⟩,(R Z1105 u118 118),Z1741,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3921,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1291 u58 58) u154 154),(R u54 (R u6 Z1915 6) 54),(R u51 Z2652 51)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u54 Z2863 54),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z802 1),Z4023,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2161⟩,⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z4132,Z984,Z984⟩,Z1623,Z2351⟩,⟨⟨Z527,Z3633,Z527,Z527⟩,(R u71 Z1148 71),(R (R Z1798 u107 107) u115 115),Z2476⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u123 (R u91 Z1355 91) 123),(R u7 Z1967 7),Z2686⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2909 u118 118),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z858,Z4044,Z858,Z858⟩,Z1517,Z2260⟩,⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1027 u5 5),(R Z4159 u124 124),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1647 1),Z2371⟩,⟨⟨Z562,Z3749,Z562,Z562⟩,Z1186,Z1841,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 Z700 7),Z3961,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1393,(R u71 Z2002 71),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3210 u118 118) u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z889,Z4079,Z889,Z889⟩,(R u63 Z1543 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z428,Z3498,Z428,Z428⟩,Z1057,Z1704,(R u63 Z2396 63)⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,Z1214,Z1880,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z735,Z3981,Z735,Z735⟩,Z1428,Z2042,(R u54 Z2767 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2820 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,Z4007,Z778,Z778⟩,Z1481,Z2117⟩,⟨⟨(R u7 Z292 7),Z3321,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z957,Z4106,Z957,Z957⟩,(R (R Z1610 u64 64) u160 160),Z2335⟩,⟨⟨Z469,Z3585,Z469,Z469⟩,(R u7 Z1118 7),Z1745,Z2462⟩,⟨⟨(R u6 Z635 6),Z3925,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1923 6),(R u51 Z2657 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2890,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u1 Z809 1),Z4028,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z315,Z3382,Z315,Z315⟩,⟨Z992,(R Z4137 u124 124),Z992,Z992⟩,Z1629,Z2357⟩,⟨⟨Z532,Z3641,Z532,Z532⟩,(R u71 Z1155 71),Z1812,Z2480⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u123 (R u91 Z1366 91) 123),(R u7 Z1974 7),(R (R Z2695 u115 115) u124 124)⟩⟩,⟨⟨⟨Z141,(R u57 Z2927 57),Z141,Z141⟩,⟨Z868,Z4050,Z868,Z868⟩,Z1522,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u1 Z383 1),Z3445,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,(R Z4165 u124 124),Z1035,Z1035⟩,(R u1 Z1656 1),Z2380⟩,⟨⟨Z566,Z3813,Z566,Z566⟩,Z1191,Z1847,Z2541⟩,⟨⟨(R u7 Z706 7),Z3965,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1400 u27 27),Z2011,(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z896,Z4085,Z896,Z896⟩,(R Z1555 u27 27),Z2304⟩,⟨⟨Z437,Z3517,Z437,Z437⟩,(R u6 Z1069 6),Z1716,Z2410⟩,⟨⟨(R Z605 u5 5),Z3905,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u57 Z1226 57),Z1886,(R u51 Z2610 51)⟩,⟨⟨Z749,Z3987,Z749,Z749⟩,Z1439,Z2049,(R u54 Z2775 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z787,Z4011,Z787,Z787⟩,Z1485,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z972 u148 148),Z4111,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1614,Z2340⟩,⟨⟨(R u43 Z478 43),Z3603,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u7 Z1126 7),(R u43 Z1751 43),Z2466⟩,⟨⟨(R u6 Z644 6),Z3931,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1312,(R u70 Z1938 70),Z2661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2895,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z824 65),Z4034,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,(R u43 Z2183 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3388,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1001,Z4143,Z1001,Z1001⟩,Z1634,Z2361⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3689,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1168,(R (R Z1825 u44 44) u164 164),Z2485⟩,⟨⟨(R u70 Z679 70),Z3951,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R Z1979 u167 167),(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z164,(R u54 Z3178 54),Z164,Z164⟩,⟨Z873,Z4055,Z873,Z873⟩,Z1528,Z2276⟩,⟨⟨(R u65 Z396 65),Z3471,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1043,(R u65 Z1673 65),(R u63 Z2385 63)⟩,⟨⟨Z575,Z3854,Z575,Z575⟩,Z1198,Z1851,(R u54 Z2553 54)⟩,⟨⟨(R u71 Z720 71),Z3971,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1406 91),Z2023,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3304,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u51 Z905 51),Z4090,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u91 Z1565 91),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z446,Z3524,Z446,Z446⟩,(R u54 (R u6 Z1076 6) 54),Z1722,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z612,Z3911,Z612,Z612⟩,Z1269,Z1895,(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z758,Z3991,Z758,Z758⟩,(R (R Z1452 u61 61) u157 157),Z2060,(R u54 Z2779 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2857 u115 115) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z792,Z4018,Z792,Z792⟩,Z1490,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z977 u148 148),Z4118,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1618,Z2345⟩,⟨⟨(R u91 Z503 91),Z3610,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u71 Z1139 71),(R u51 (R u43 Z1763 43) 51),Z2470⟩,⟨⟨(R u6 Z651 6),Z3935,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1949 70),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z847,Z4039,Z847,Z847⟩,Z1512,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3415,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1005,Z4149,Z1005,Z1005⟩,Z1638,Z2366⟩,⟨⟨Z554,Z3742,Z554,Z554⟩,Z1176,Z1834,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3955,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,(R u71 Z1994 71),(R u54 Z2710 54)⟩⟩,⟨⟨⟨Z190,(R (R (R Z3206 u118 118) u122 122) u125 125),Z190,Z190⟩,⟨Z880,(R Z4060 u124 124),Z880,Z880⟩,Z1532,Z2283⟩,⟨⟨Z421,Z3488,Z421,Z421⟩,(R Z1053 u69 69),Z1695,(R u63 Z2390 63)⟩,⟨⟨Z579,Z3896,Z579,Z579⟩,Z1207,(R Z1874 u5 5),Z2583⟩,⟨⟨(R u71 Z727 71),Z3975,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,Z2034,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3311 u124 124) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u91 Z926 91),Z4095,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1584 u127 127),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z453,Z3553,Z453,Z453⟩,(R u70 Z1091 70),Z1730,Z2439⟩,⟨⟨Z619,Z3915,Z619,Z619⟩,Z1275,Z1905,(R u51 Z2648 51)⟩,⟨⟨Z764,Z3997,Z764,Z764⟩,Z1457,(R u57 Z2070 57),(R u63 (R u51 Z2811 51) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 (R u51 Z2817 51) 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z772,Z4002,Z772,Z772⟩,(R Z1478 u125 125),(R u57 (R u43 Z2080 43) 57)⟩,⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z952,Z4102,Z952,Z952⟩,Z1595,Z2332⟩,⟨⟨Z463,Z3581,Z463,Z463⟩,Z1110,Z1742,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3922,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1918 6),(R u51 Z2653 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2869,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z804 1),Z4024,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z4133,Z986,Z986⟩,Z1626,Z2353⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,(R u71 Z1150 71),Z1799,Z2477⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u123 (R u91 Z1357 91) 123),(R u7 Z1968 7),Z2689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z860,(R Z4045 u124 124),Z860,Z860⟩,Z1518,Z2262⟩,⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1028 u5 5),Z4160,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1649 1),Z2372⟩,⟨⟨Z563,Z3756,Z563,Z563⟩,Z1187,Z1842,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 Z701 7),Z3962,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1394,(R u71 Z2003 71),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u63 Z3231 63),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z892,Z4081,Z892,Z892⟩,(R u63 Z1544 63),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z431,Z3500,Z431,Z431⟩,(R u6 Z1060 6),Z1707,(R u63 Z2398 63)⟩,⟨⟨(R Z601 u5 5),Z3902,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1215,Z1881,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,Z1429,Z2043,(R u54 Z2768 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2821 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z781,Z4008,Z781,Z781⟩,Z1482,Z2124⟩,⟨⟨(R u7 Z294 7),Z3322,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z958,Z4108,Z958,Z958⟩,(R (R Z1611 u64 64) u160 160),Z2336⟩,⟨⟨Z472,Z3586,Z472,Z472⟩,(R u7 Z1120 7),Z1746,Z2463⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1306,(R u54 (R u6 Z1924 6) 54),Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2891,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u1 Z811 1),(R Z4029 u124 124),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,Z4138,Z995,Z995⟩,Z1630,Z2358⟩,⟨⟨Z535,Z3661,Z535,Z535⟩,(R u71 Z1156 71),(R (R Z1820 u44 44) u164 164),Z2482⟩,⟨⟨(R u70 Z674 70),Z3946,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u123 (R u91 Z1367 91) 123),(R u7 Z1976 7),(R (R Z2697 u115 115) u124 124)⟩⟩,⟨⟨⟨Z161,(R u57 Z2928 57),Z161,Z161⟩,⟨Z870,Z4051,Z870,Z870⟩,Z1523,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u1 Z385 1),Z3446,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1037,(R u1 Z1658 1),Z2381⟩,⟨⟨Z568,Z3816,Z568,Z568⟩,Z1193,Z1848,(R u54 Z2547 54)⟩,⟨⟨(R Z709 u143 143),Z3966,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u91 Z1402 91),Z2016,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z897,Z4086,Z897,Z897⟩,(R u91 Z1561 91),Z2306⟩,⟨⟨Z440,Z3519,Z440,Z440⟩,(R u6 Z1071 6),Z1718,Z2412⟩,⟨⟨Z607,Z3906,Z607,Z607⟩,(R u57 Z1234 57),Z1889,(R u51 Z2613 51)⟩,⟨⟨Z751,Z3988,Z751,Z751⟩,Z1440,Z2051,(R u54 Z2776 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2836,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z789,Z4012,Z789,Z789⟩,Z1486,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z973 u148 148),Z4114,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1615,Z2341⟩,⟨⟨(R u43 Z481 43),Z3606,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u7 Z1127 7),(R u51 Z1752 51),Z2467⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1316 u89 89),(R u70 Z1940 70),Z2662⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2902,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u65 Z830 65),Z4035,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,(R u43 Z2185 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3390,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,(R Z4144 u124 124),Z1002,Z1002⟩,Z1635,Z2362⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3690,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1170,Z1827,Z2486⟩,⟨⟨Z682,Z3952,Z682,Z682⟩,Z1386,(R u71 Z1988 71),(R u54 Z2704 54)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z187,Z187⟩,⟨Z875,Z4056,Z875,Z875⟩,Z1529,Z2278⟩,⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1045,(R u65 Z1679 65),(R u43 Z2387 43)⟩,⟨⟨Z576,Z3866,Z576,Z576⟩,Z1200,Z1852,(R u54 Z2554 54)⟩,⟨⟨(R u71 Z721 71),Z3972,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1407 91),Z2025,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3305,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u51 Z911 51),Z4091,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u91 Z1566 91),(R Z2324 u105 105)⟩,⟨⟨Z448,Z3545,Z448,Z448⟩,(R u54 (R u6 Z1077 6) 54),Z1724,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z613,Z3912,Z613,Z613⟩,Z1271,(R Z1900 u69 69),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z760,Z3992,Z760,Z760⟩,(R (R Z1453 u61 61) u157 157),Z2061,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2858 u115 115) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z795 1),Z4019,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2154⟩,⟨⟨(R u71 Z308 71),Z3359,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z978,Z4119,Z978,Z978⟩,Z1620,Z2346⟩,⟨⟨(R u91 Z506 91),Z3611,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u71 Z1142 71),Z1773,Z2471⟩,⟨⟨(R u6 Z653 6),Z3936,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1320 u89 89) u122 122),(R Z1952 u118 118),Z2666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2906 u118 118),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z849,Z4040,Z849,Z849⟩,Z1513,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨Z368,Z3417,Z368,Z368⟩,⟨Z1019,(R Z4150 u124 124),Z1019,Z1019⟩,Z1639,Z2367⟩,⟨⟨Z557,Z3743,Z557,Z557⟩,Z1178,Z1836,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z694 7),Z3956,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,(R u71 Z1997 71),Z2712⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3207 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z882,Z4061,Z882,Z882⟩,Z1533,Z2287⟩,⟨⟨Z424,Z3489,Z424,Z424⟩,(R Z1054 u69 69),Z1696,(R u63 Z2392 63)⟩,⟨⟨Z580,Z3897,Z580,Z580⟩,Z1210,(R Z1875 u5 5),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3976,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2035,(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3312 u124 124) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u91 Z929 91),Z4097,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1587,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z454,Z3555,Z454,Z454⟩,(R u70 Z1095 70),Z1731,Z2444⟩,⟨⟨Z622,Z3916,Z622,Z622⟩,Z1277,(R u6 Z1909 6),(R u51 Z2649 51)⟩,⟨⟨Z766,Z3998,Z766,Z766⟩,Z1462,(R u57 Z2072 57),(R u51 Z2812 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u51 Z2818 51),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z775,Z4005,Z775,Z775⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2081 57)⟩,⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z953,Z4104,Z953,Z953⟩,Z1601,Z2333⟩,⟨⟨Z466,Z3582,Z466,Z466⟩,(R u7 Z1113 7),Z1743,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z631 u69 69),Z3923,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1920 6),(R u51 Z2655 51)⟩⟩,⟨⟨⟨Z35,(R u54 Z2875 54),Z35,Z35⟩,⟨(R u1 Z806 1),Z4025,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R Z2165 u105 105)⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z989,Z4135,Z989,Z989⟩,Z1627,Z2354⟩,⟨⟨Z529,Z3637,Z529,Z529⟩,(R u71 Z1152 71),Z1803,Z2478⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u123 (R u91 Z1358 91) 123),(R u7 Z1971 7),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2911 u118 118),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z863,Z4046,Z863,Z863⟩,Z1519,Z2264⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1032,(R Z4162 u124 124),Z1032,Z1032⟩,(R u1 Z1650 1),Z2374⟩,⟨⟨Z564,Z3810,Z564,Z564⟩,Z1189,Z1845,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z703 7),Z3963,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,(R u71 Z2004 71),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z894,Z4082,Z894,Z894⟩,(R u63 Z1549 63),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z433,Z3501,Z433,Z433⟩,(R u6 Z1063 6),Z1710,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R Z602 u5 5),Z3903,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1223 57),Z1883,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z745,Z3983,Z745,Z745⟩,Z1431,Z2045,(R u54 Z2770 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 (R u51 Z2823 51) 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z784,(R Z4009 u124 124),Z784,Z784⟩,Z1483,Z2126⟩,⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z959,Z4109,Z959,Z959⟩,(R (R Z1612 u64 64) u160 160),Z2337⟩,⟨⟨Z473,Z3598,Z473,Z473⟩,(R u7 Z1122 7),(R u43 Z1748 43),Z2464⟩,⟨⟨(R u6 Z641 6),Z3929,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1307,(R u54 (R u6 Z1925 6) 54),Z2659⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2892,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z814 u145 145),Z4030,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1505,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z4140,Z998,Z998⟩,Z1632,Z2359⟩,⟨⟨Z538,Z3663,Z538,Z538⟩,Z1158,(R (R Z1823 u44 44) u164 164),Z2483⟩,⟨⟨(R u70 Z676 70),Z3947,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u123 (R u91 Z1368 91) 123),(R u7 Z1977 7),(R (R Z2698 u115 115) u124 124)⟩⟩,⟨⟨⟨Z162,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z162,Z162⟩,⟨Z871,Z4052,Z871,Z871⟩,Z1525,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u1 Z386 1),Z3469,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1039,(R Z1661 u161 161),Z2382⟩,⟨⟨Z569,Z3817,Z569,Z569⟩,Z1194,Z1849,(R u54 Z2548 54)⟩,⟨⟨(R u71 Z714 71),Z3969,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1403 91),Z2019,(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z898,(R Z4087 u124 124),Z898,Z898⟩,Z1562,Z2311⟩,⟨⟨Z442,Z3521,Z442,Z442⟩,(R u54 (R u6 Z1073 6) 54),Z1720,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,(R u57 Z1235 57),Z1890,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z752,Z3989,Z752,Z752⟩,(R (R Z1450 u61 61) u157 157),Z2054,(R u54 Z2777 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2853 u115 115) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,Z4015,Z790,Z790⟩,Z1487,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z975 u148 148),Z4115,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1616,Z2342⟩,⟨⟨(R Z495 u27 27),Z3608,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u7 Z1129 7),(R u51 (R u43 Z1754 43) 51),Z2468⟩,⟨⟨(R u6 Z648 6),(R Z3933 u124 124),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1944 70),Z2663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2903,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z4036,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,(R u43 Z2188 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3412,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,Z4145,Z1003,Z1003⟩,Z1636,Z2363⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3694,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1172,Z1828,Z2487⟩,⟨⟨Z686,Z3953,Z686,Z686⟩,Z1387,(R u71 Z1991 71),(R u54 Z2706 54)⟩⟩,⟨⟨⟨Z188,Z3200,Z188,Z188⟩,⟨Z876,Z4058,Z876,Z876⟩,Z1530,Z2280⟩,⟨⟨(R u65 Z405 65),Z3473,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1048,(R (R Z1687 u105 105) u113 113),(R u63 (R u43 Z2388 43) 63)⟩,⟨⟨Z577,Z3868,Z577,Z577⟩,Z1202,Z1860,(R u54 Z2560 54)⟩,⟨⟨(R u71 Z723 71),(R Z3973 u124 124),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1409 91),Z2028,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3306,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z919 u27 27),Z4093,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1571 91),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z450,Z3546,Z450,Z450⟩,(R u70 Z1086 70),Z1725,Z2435⟩,⟨⟨Z616,Z3913,Z616,Z616⟩,Z1272,(R Z1901 u69 69),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z761,Z3993,Z761,Z761⟩,(R (R Z1454 u61 61) u157 157),Z2063,(R u51 Z2807 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z798 1),Z4020,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2156⟩,⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z980,(R Z4120 u124 124),Z980,Z980⟩,Z1621,Z2348⟩,⟨⟨(R u91 Z512 91),Z3613,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u71 Z1144 71),(R (R Z1796 u107 107) u115 115),Z2473⟩,⟨⟨(R Z656 u142 142),Z3939,(R Z656 u142 142),(R Z656 u142 142)⟩,(R Z1321 u122 122),Z1958,Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2907 u118 118),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z854,Z4041,Z854,Z854⟩,Z1514,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),Z3422,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,Z1640,Z2368⟩,⟨⟨Z558,Z3745,Z558,Z558⟩,Z1181,Z1837,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z695 7),Z3957,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1391,(R u71 Z1999 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3208 u118 118) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z884,Z4077,Z884,Z884⟩,Z1534,Z2289⟩,⟨⟨Z425,Z3491,Z425,Z425⟩,(R Z1055 u69 69),Z1698,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z590,Z3899,Z590,Z590⟩,Z1212,(R Z1876 u5 5),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3979,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,Z2038,(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3313 u124 124) u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u91 Z935 91),Z4098,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1589,Z2329⟩,⟨⟨Z457,Z3557,Z457,Z457⟩,(R u70 Z1097 70),Z1733,Z2450⟩,⟨⟨Z625,Z3917,Z625,Z625⟩,Z1281,(R u6 Z1912 6),(R u51 Z2650 51)⟩,⟨⟨Z768,Z3999,Z768,Z768⟩,Z1468,(R u57 Z2074 57),(R u51 Z2813 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u51 Z2819 51),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z777,Z4006,Z777,Z777⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2083 57)⟩,⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z954,Z4105,Z954,Z954⟩,(R (R Z1609 u64 64) u160 160),Z2334⟩,⟨⟨Z468,Z3583,Z468,Z468⟩,(R u7 Z1116 7),Z1744,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z633,Z3924,Z633,Z633⟩,(R (R Z1294 u58 58) u154 154),(R u54 (R u6 Z1921 6) 54),(R u51 Z2656 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2884 u64 64) u184 184),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z808 1),Z4027,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z990,Z4136,Z990,Z990⟩,Z1628,Z2356⟩,⟨⟨Z530,Z3639,Z530,Z530⟩,(R u71 Z1153 71),Z1806,Z2479⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1365 91),(R u7 Z1973 7),(R (R Z2694 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z866,Z4049,Z866,Z866⟩,Z1520,Z2267⟩,⟨⟨(R u1 Z382 1),Z3443,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1034,Z4163,Z1034,Z1034⟩,(R u1 Z1653 1),Z2377⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,Z1190,Z1846,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z704 7),Z3964,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1396 u27 27),Z2005,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z895,Z4083,Z895,Z895⟩,(R u63 Z1550 63),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z434,Z3505,Z434,Z434⟩,(R u54 (R u6 Z1067 6) 54),Z1715,(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨(R Z604 u5 5),Z3904,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 Z1225 57),Z1884,(R u51 Z2606 51)⟩,⟨⟨Z746,Z3984,Z746,Z746⟩,Z1434,Z2048,(R u54 Z2771 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 (R u51 Z2824 51) 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z786,(R Z4010 u124 124),Z786,Z786⟩,Z1484,Z2135⟩,⟨⟨(R u7 Z296 7),Z3325,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z963,(R Z4110 u124 124),Z963,Z963⟩,(R (R Z1613 u64 64) u160 160),Z2339⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,(R u7 Z1124 7),(R u51 Z1749 51),Z2465⟩,⟨⟨(R u6 Z642 6),Z3930,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1309,(R u70 Z1935 70),Z2660⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2893,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,(R u43 Z2181 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z4142,Z999,Z999⟩,Z1633,Z2360⟩,⟨⟨Z539,Z3670,Z539,Z539⟩,Z1163,(R (R Z1824 u44 44) u164 164),Z2484⟩,⟨⟨(R u70 Z677 70),Z3948,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 (R Z1369 u89 89) 91),(R u7 Z1978 7),Z2700⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨Z872,Z4054,Z872,Z872⟩,Z1526,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R Z391 u137 137),Z3470,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1041,(R u65 Z1670 65),(R u43 Z2383 43)⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,Z1196,Z1850,Z2551⟩,⟨⟨(R u71 Z717 71),Z3970,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1404 91),Z2022,(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u51 Z902 51),Z4088,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1563,Z2317⟩,⟨⟨Z443,Z3522,Z443,Z443⟩,(R u6 Z1074 6),Z1721,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z610,Z3908,Z610,Z610⟩,(R Z1237 u27 27),Z1892,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z755,Z3990,Z755,Z755⟩,(R (R Z1451 u61 61) u157 157),Z2059,(R u54 Z2778 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2854 u115 115) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z4016,Z791,Z791⟩,Z1488,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z976 u148 148),Z4116,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1617,Z2343⟩,⟨⟨Z501,Z3609,Z501,Z501⟩,(R u7 Z1130 7),(R u51 (R u43 Z1760 43) 51),Z2469⟩,⟨⟨(R u6 Z650 6),(R Z3934 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1946 70),Z2664⟩⟩,⟨⟨⟨Z88,Z2904,Z88,Z88⟩,⟨Z845,Z4037,Z845,Z845⟩,Z1511,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3413,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z4148,Z1004,Z1004⟩,Z1637,Z2365⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3696,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1174,Z1833,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z688 7),Z3954,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1388,(R u71 Z1993 71),(R u54 Z2707 54)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3205 u118 118) u122 122) u125 125),Z189,Z189⟩,⟨Z878,Z4059,Z878,Z878⟩,Z1531,Z2281⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3475,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1051 u69 69),Z1693,(R u43 Z2389 43)⟩,⟨⟨Z578,Z3895,Z578,Z578⟩,Z1204,Z1869,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z726 71),(R Z3974 u124 124),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,Z2033,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3310,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z925,Z4094,Z925,Z925⟩,(R u91 Z1572 91),(R Z2326 u125 125)⟩,⟨⟨Z451,Z3550,Z451,Z451⟩,(R u70 Z1089 70),Z1727,Z2437⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,Z1274,(R Z1902 u69 69),Z2647⟩,⟨⟨Z763,Z3994,Z763,Z763⟩,Z1456,(R u57 (R u43 Z2067 43) 57),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u54 Z2862 54),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z800 1),Z4021,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1493,Z2158⟩,⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z4121,Z981,Z981⟩,Z1622,Z2350⟩,⟨⟨(R Z522 u107 107),Z3632,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u71 Z1146 71),(R (R Z1797 u107 107) u115 115),Z2475⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1354 91),(R u7 Z1965 7),Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2908 u118 118),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z856,Z4043,Z856,Z856⟩,Z1516,(R (R (R u43 Z2196 43) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z4158,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),Z2369⟩,⟨⟨Z560,Z3746,Z560,Z560⟩,Z1184,Z1839,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z697 7),Z3958,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,(R u71 Z2000 71),Z2742⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z886,Z4078,Z886,Z886⟩,(R u63 Z1538 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z427,Z3495,Z427,Z427⟩,(R Z1056 u69 69),Z1701,(R u43 Z2395 43)⟩,⟨⟨Z596,Z3900,Z596,Z596⟩,Z1213,Z1879,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1427 u124 124),Z2039,(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3315 u124 124) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z947 u115 115),(R Z4099 u124 124),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1590,Z2330⟩,⟨⟨Z459,Z3559,Z459,Z459⟩,(R u70 Z1100 70),Z1736,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3918,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1286,(R u6 Z1914 6),(R u51 Z2651 51)⟩,⟨⟨Z769,Z4000,Z769,Z769⟩,(R (R Z1476 u89 89) u125 125),(R u57 (R u43 Z2076 43) 57),(R u63 Z2814 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463184 ok2463184)
