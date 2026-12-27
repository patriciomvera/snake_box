import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2422890 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9372022478413690945710) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 12215001142) (lf 6644129827) (lf 6644129827)) (lf 33539064487963) (lf 14967054487)) (node (node (lf 647185) (lf 140203706269886) (lf 647185) (lf 647185)) (node (lf 252227970163589156) (lf 126456320278586) (lf 252227970163589156) (lf 252227970163589156)) (lf 104465954111648) (lf 139103053766869)) (node (node (lf 117110136316053) (lf 3260721) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 48933166948361) (lf 7248314404)) (node (node (lf 120409073868947) (lf 1187973) (lf 120409073868947) (lf 120409073868947)) (lf 33538930286629) (lf 5436465227) (lf 68726792478797))) (node (node (node (lf 873787397950718084) (lf 132507192074417) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020202019) (lf 16912621692) (lf 3020202019) (lf 3020202019)) (lf 855786745484361882) (lf 5973286937)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289417) (lf 138552693194836) (lf 128104984289417) (lf 128104984289417)) (lf 13624713411) (lf 8523603999)) (node (node (lf 10671562903) (lf 3293509) (lf 10671562903) (lf 10671562903)) (lf 12819226791) (lf 8560262142083443769540) (lf 127008828350631)) (node (node (lf 3394471143134332141588) (lf 14630821978) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 99517749035156) (lf 14966972615) (lf 139104396091565))) (node (node (node (lf 1237127) (lf 6577340466) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 100066832859176) (lf 25841275035683) (lf 25841275035683)) (lf 69823216705591) (lf 423388948615217178)) (node (node (lf 5570224147) (lf 3293455) (lf 5570224147) (lf 5570224147)) (node (lf 102815948431523) (lf 139654889193596) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 6241853521)) (node (node (lf 84122774184073) (lf 3162451) (lf 84122774184073) (lf 84122774184073)) (lf 11879686313) (lf 129206375243971) (lf 1925227)) (node (node (lf 6375596055) (lf 10201653272) (lf 6375596055) (lf 6375596055)) (lf 100617327796375) (lf 132505178595529) (lf 69826572574767))) (node (node (node (lf 368669) (lf 140754468831452) (lf 368669) (lf 368669)) (node (lf 100617059377319) (lf 128654940913716) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 8389369947)) (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (lf 3288703013) (lf 113812943986883) (lf 7181459523)) (node (node (lf 7969822190145161560200) (lf 3162479) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12282405043) (lf 7315529805) (lf 130307900137643)) (node (node (lf 2214846489) (lf 15436144742) (lf 2214846489) (lf 2214846489)) (lf 3825541145) (lf 51133264076821) (lf 132507192058063)))) (node (node (node (node (lf 548883) (lf 62129856716849) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 13422960712) (lf 12013838499) (lf 12013838499)) (lf 279256166205636650) (lf 122060287819926)) (node (node (lf 647199) (lf 17249050865) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970560958624) (lf 139103053717709)) (node (node (lf 7822230218758660702340) (lf 3244349) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468971) (lf 396356904081195016) (lf 60480052543558)) (node (node (lf 981886983952621714) (lf 11275378728) (lf 981886983952621714) (lf 981886983952621714)) (lf 270246767524986900) (lf 6375989323) (lf 7584194605))) (node (node (node (lf 303109) (lf 141303419347121) (lf 303109) (lf 303109)) (node (lf 3557105701) (lf 98966247473176) (lf 3557105701) (lf 3557105701)) (lf 68723570860077) (lf 14564368537)) (node (node (lf 401425) (lf 3293449) (lf 401425) (lf 401425)) (node (lf 8560118005452542083208) (lf 131956025983066) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235375299) (lf 14967070927)) (node (node (lf 12282159251) (lf 3227975) (lf 12282159251) (lf 12282159251)) (lf 1450033) (lf 8560262142083443769480) (lf 8781695141208057757862)) (node (node (lf 10805813397) (lf 15704563818) (lf 10805813397) (lf 10805813397)) (lf 34638307680295) (lf 1712209) (lf 9298240007368015970476))) (node (node (node (lf 40134926082057) (lf 68726792364093) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 119858042454056) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 122610379350171)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (lf 129204361715875) (lf 117111747322053) (lf 51683221241888)) (node (node (lf 119307817394327) (lf 3342675) (lf 119307817394327) (lf 119307817394327)) (lf 8855234388183685070992) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 828762948696850582) (lf 1080978823360086160) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 8523726910) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 102266795671606) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3162407) (lf 46732801187861) (lf 46732801187861)) (lf 7315234853) (lf 127007486189767) (lf 15504007331)) (node (node (lf 50031738740763) (lf 3309935) (lf 50031738740763) (lf 50031738740763)) (lf 12550856883) (lf 14027432139) (lf 129207851638955)) (node (node (lf 10805829785) (lf 16107233392) (lf 10805829785) (lf 10805829785)) (lf 12416639145) (lf 396363501956268052) (lf 140203773485287)))) (node (node (node (node (lf 1335429) (lf 508967238280806448) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 14630920282) (lf 15235080355) (lf 15235080355)) (lf 279255615845777434) (lf 1777753)) (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 128656283091016) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 1135028616763703452)) (node (node (lf 30238247673875) (lf 3211583) (lf 30238247673875) (lf 30238247673875)) (lf 4058562945784431853606) (lf 128107668906183) (lf 60480052314150)) (node (node (lf 4093878299) (lf 12214902838) (lf 4093878299) (lf 4093878299)) (lf 101716973740197) (lf 7449862223) (lf 8389500973))) (node (node (node (lf 1351813) (lf 9445818464107210014896) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 116558433779736) (lf 99517145063587) (lf 99517145063587)) (lf 11658617006051033448476) (lf 1794139)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 58827831877675) (lf 131956831289446) (lf 58827831877675) (lf 58827831877675)) (lf 4899512387) (lf 140202699612319)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (lf 11216124826914795126800) (lf 58829979639883) (lf 132506789404873)) (node (node (lf 1302559) (lf 16912523388) (lf 1302559) (lf 1302559)) (lf 279253966913945622) (lf 7583965263) (lf 62129856929895))) (node (node (node (lf 110512261243017) (lf 68726725247036) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 12819325103) (lf 999920078253801626)) (node (node (lf 12013723795) (lf 3277079) (lf 12013723795) (lf 12013723795)) (lf 1053937981860438178) (lf 954875284410613892) (lf 1859683)) (node (node (lf 88520954912905) (lf 3211615) (lf 88520954912905) (lf 88520954912905)) (lf 3557187619) (lf 1053962173398221003) (lf 495455339820105770)) (node (node (lf 12819095707) (lf 12483354682) (lf 12819095707) (lf 12819095707)) (lf 31339772813353) (lf 5704933395) (lf 110620845065368920025317422))) (node (node (node (lf 1417349) (lf 141304358887615) (lf 1417349) (lf 1417349)) (node (lf 8486285992611741450374) (lf 126456051843126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819308721) (lf 8389369941)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (lf 15906218155) (lf 15503777987) (lf 7315677253)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 12550824083) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (lf 12416622745) (lf 119311307415701) (lf 140203773485231)))) (node (node (node (node (lf 1597575) (lf 141303419363565) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 15704662122) (lf 1351717) (lf 1351717)) (lf 104466155454634) (lf 5973385289)) (node (node (lf 1695879) (lf 3260675) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 6376087631)) (node (node (lf 10256632915856606773254) (lf 3350935) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16040468655) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 6241394717) (lf 13422862408) (lf 6241394717) (lf 6241394717)) (lf 828761849185206420) (lf 16040730831) (lf 132507057873069))) (node (node (node (lf 188423) (lf 9445818463007429755056) (lf 188423) (lf 188423)) (node (lf 810740302977712260) (lf 131951596797976) (lf 810740302977712260) (lf 810740302977712260)) (lf 11658900734476825231388) (lf 51133398278171)) (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 10994736874783114616866) (lf 138554169589866) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 6376104025)) (node (node (lf 3246879172297385738248) (lf 3342667) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 132503030849709) (lf 113813212455107) (lf 131957033582792)) (node (node (lf 2080595991) (lf 1187847) (lf 2080595991) (lf 2080595991)) (lf 101717107957911) (lf 7583965257) (lf 69826572574823))) (node (node (node (lf 237585) (lf 17181941996) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 109963242962996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819292319) (lf 122060489179290)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (lf 3288703019) (lf 56630151028807) (lf 811043)) (node (node (lf 7969714099905612644488) (lf 3195245) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691405331) (lf 6241755211) (lf 131407546245323)) (node (node (lf 14966841503) (lf 14228185172) (lf 14966841503) (lf 14966841503)) (lf 3825655833) (lf 1744981) (lf 140203907735787))) (node (node (node (lf 1679533) (lf 140754603065534) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 139650191573046) (lf 26940786663461) (lf 26940786663461)) (lf 17248542881) (lf 68725718556749)) (node (node (lf 117108525670547) (lf 3326251) (lf 117108525670547) (lf 117108525670547)) (lf 1062946280693907620) (lf 44535120453701) (lf 7248560196)) (node (node (lf 120409073885339) (lf 1106053) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579221) (lf 15906480325) (lf 68727060930667)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 1531963) (lf 120960776315028) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 548869) (lf 1974385) (lf 548869) (lf 548869)) (node (lf 3615787041520735256611) (lf 12482723857) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 34638576115755) (lf 14564253847)) (node (node (lf 385031) (lf 141304359002353) (lf 385031) (lf 385031)) (node (lf 252224121671548936) (lf 128655343566906) (lf 252224121671548936) (lf 252224121671548936)) (lf 140750240546992) (lf 121510733455517)) (node (node (lf 117110136348821) (lf 3309873) (lf 117110136348821) (lf 117110136348821)) (lf 7449485359) (lf 396360752573235268) (lf 1892455)) (node (node (lf 837756402579759250) (lf 10200743941) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638464533) (lf 5436465223) (lf 68726792478765))) (node (node (node (lf 1089541) (lf 141303419347177) (lf 1089541) (lf 1089541)) (node (lf 3557072931) (lf 17046683665) (lf 3557072931) (lf 3557072931)) (lf 33539064504365) (lf 729113)) (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 6789194545579406164104) (lf 139652204838996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235326147) (lf 69825364451407)) (node (node (lf 12282175639) (lf 3342661) (lf 12282175639) (lf 12282175639)) (lf 16040452263) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 10805813403) (lf 15435874309) (lf 10805813403) (lf 10805813403)) (lf 101167217803412) (lf 16040714439) (lf 1135039063399416012))) (node (node (node (lf 1368199) (lf 1859763) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 102265856147496) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 414381199000682522)) (node (node (lf 3422773267) (lf 3326223) (lf 3422773267) (lf 3422773267)) (lf 129204227498147) (lf 112713432342723) (lf 6241787937)) (node (node (lf 101715094462613) (lf 3195219) (lf 101715094462613) (lf 101715094462613)) (lf 132503030833321) (lf 129207314784459) (lf 61030211084363)) (node (node (lf 6375858207) (lf 11274616839) (lf 6375858207) (lf 6375858207)) (lf 105015642742935) (lf 132505178579145) (lf 69826438324327))) (node (node (node (lf 630813) (lf 2089087) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 131953475846196) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 6241869853)) (node (node (lf 29139004497941) (lf 3195173) (lf 29139004497941) (lf 29139004497941)) (lf 4094042157) (lf 13490512067) (lf 7181459491)) (node (node (lf 1269787) (lf 3211631) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 6241755205) (lf 131407411962059)) (node (node (lf 2214830105) (lf 15704342535) (lf 2214830105) (lf 2214830105)) (lf 12416639157) (lf 51132995510293) (lf 132507192058031)))) (node (node (node (node (lf 548899) (lf 62129722499121) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 14227767313) (lf 15235063971) (lf 15235063971)) (lf 279256166205636634) (lf 14899937430)) (node (node (lf 647215) (lf 141304291885296) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 116561655005256) (lf 101716168335525) (lf 101716168335525)) (lf 140749837828256) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 3277117) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243495) (lf 396360752573235208) (lf 60480052543526)) (node (node (lf 1286173) (lf 12080021509) (lf 1286173) (lf 1286173)) (lf 252230719546621972) (lf 7449731147) (lf 68727060930637))) (node (node (node (lf 565253) (lf 141303419314385) (lf 565253) (lf 565253)) (node (lf 3557138469) (lf 100065759117336) (lf 3557138469) (lf 3557138469)) (lf 68723570860061) (lf 14564270233)) (node (node (lf 663569) (lf 3326217) (lf 663569) (lf 663569)) (node (lf 8560118009301034123400) (lf 138553095848026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1017924579749298371) (lf 17114587355)) (node (node (lf 12282224791) (lf 3260743) (lf 12282224791) (lf 12282224791)) (lf 62125695688745) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 14832378013) (lf 16107044869) (lf 14832378013) (lf 14832378013)) (lf 30239992635415) (lf 5436465229) (lf 1135037413930401964))) (node (node (node (lf 79790579942186610048679940) (lf 8389492828) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 126455112319016) (lf 56628540153895) (lf 56628540153895)) (lf 11732412989545260630046) (lf 121510733373595)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (lf 129205167055019) (lf 7822338331541218279556) (lf 51683221176352)) (node (node (lf 101715094462601) (lf 3178845) (lf 101715094462601) (lf 101715094462601)) (lf 1466419) (lf 129207314768067) (lf 61030076801099)) (node (node (lf 12819112095) (lf 12214255623) (lf 12819112095) (lf 12819112095)) (lf 855785096552431766) (lf 1080978823225868432) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 8523595838) (lf 1417361) (lf 1417361)) (node (lf 127005875298467) (lf 109963377180726) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7315365933) (lf 15503794375) (lf 15772442819)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 12282388643) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 10805813401) (lf 16912449543) (lf 10805813401) (lf 10805813401)) (lf 12416639129) (lf 414379549934518292) (lf 131407411994831)))) (node (node (node (node (lf 1597573) (lf 62129789599792) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 15435874321) (lf 12013887651) (lf 12013887651)) (lf 105015911276715) (lf 5973385289)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 131954818023496) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 1135028616763637916)) (node (node (lf 30238650343447) (lf 3244351) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 128106595147913) (lf 128108608643271)) (node (node (lf 6241361947) (lf 12482723845) (lf 6241361947) (lf 6241361947)) (lf 101716973740181) (lf 14027448523) (lf 110016824881924623630434348))) (node (node (node (lf 1613957) (lf 8892402629997261095088) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 119856968712216) (lf 99517413499043) (lf 99517413499043)) (lf 11658900734477227950124) (lf 52233044189267)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 58827831894059) (lf 138553901154406) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 17114587343)) (node (node (lf 18143619768329) (lf 3244363) (lf 18143619768329) (lf 18143619768329)) (lf 11216124826914660876304) (lf 58829979607107) (lf 132506789404841)) (node (node (lf 2214846487) (lf 17046683653) (lf 2214846487) (lf 2214846487)) (lf 252231819058266134) (lf 5436448841) (lf 69826572574827))) (node (node (node (lf 6198790635083801870468) (lf 68726725247036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 139649252048936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325087) (lf 122060556427418)) (node (node (lf 12013756563) (lf 3162395) (lf 12013756563) (lf 12013756563)) (lf 1053944578930204834) (lf 954875284611965060) (lf 843875)) (node (node (lf 119307817394325) (lf 3318163) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 1679437) (lf 495455339819909162)) (node (node (lf 14966579355) (lf 13422362631) (lf 14966579355) (lf 14966579355)) (lf 31339772813337) (lf 6107586627) (lf 110621361578709332567638062))) (node (node (node (lf 1679493) (lf 141304358756543) (lf 1679493) (lf 1679493)) (node (lf 8486322021408760414342) (lf 128655075131446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 17248542905) (lf 6241820701)) (node (node (lf 99516071190675) (lf 3195179) (lf 99516071190675) (lf 99516071190675)) (lf 11879686309) (lf 15503843527) (lf 7315677221)) (node (node (lf 120407194837147) (lf 57349) (lf 120407194837147) (lf 120407194837147)) (lf 6863008549520194945170) (lf 14832771277) (lf 1071985919098699946)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 101716973658265) (lf 121510330671253) (lf 140203773452495)))) (node (node (node (node (lf 1335443) (lf 132507192107185) (lf 1335443) (lf 1335443)) (node (lf 24741763391523) (lf 16107044881) (lf 24741763391523) (lf 24741763391523)) (lf 104466155454618) (lf 48933972287513)) (node (node (lf 1433759) (lf 3293443) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 126458065109076) (lf 128105521160357) (lf 128105521160357)) (lf 5570650179) (lf 8523604059)) (node (node (lf 87421443301523) (lf 3178821) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 4093878293) (lf 14227767301) (lf 4093878293) (lf 4093878293)) (lf 101167217918116) (lf 13893198023) (lf 139104127639757))) (node (node (node (lf 319495) (lf 811091) (lf 319495) (lf 319495)) (node (lf 810742502000967812) (lf 138548666662936) (lf 810742502000967812) (lf 810742502000967812)) (lf 1564735) (lf 52232909905947)) (node (node (lf 3422724115) (lf 3211535) (lf 3422724115) (lf 3422724115)) (node (lf 10994736881380318609451) (lf 139653681234026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5167980613) (lf 6376104017)) (node (node (lf 3246879176145877778440) (lf 3178833) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 11879702697) (lf 120410416455883) (lf 131957033582760)) (node (node (lf 4228112411) (lf 1105937) (lf 4228112411) (lf 4228112411)) (lf 105015777091751) (lf 101553901283135817486237712) (lf 62129856897103))) (node (node (node (lf 368657) (lf 17181941980) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 116560312827956) (lf 96218610196643) (lf 96218610196643)) (lf 17114325175) (lf 1810525)) (node (node (lf 46730922074131) (lf 3178785) (lf 46730922074131) (lf 46730922074131)) (lf 3020251173) (lf 56630151012419) (lf 7181492323)) (node (node (lf 7969822190145161576596) (lf 3244397) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 7315497035) (lf 131407546245291)) (node (node (lf 8191210140627843104918) (lf 14630469639) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 31339638497305) (lf 51132995625029) (lf 132507192090831))) (node (node (node (lf 918828892453732484) (lf 140754602934462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 26940786647049) (lf 109963645616186) (lf 26940786647049) (lf 26940786647049)) (lf 17248493745) (lf 68725718556701)) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 40136939708425) (lf 7248560164)) (node (node (lf 102815008776339) (lf 139269) (lf 102815008776339) (lf 102815008776339)) (lf 33538661834789) (lf 15906611405) (lf 8389501035)) (node (node (lf 3422871587) (lf 12080021521) (lf 3422871587) (lf 3422871587)) (lf 34638710399019) (lf 118761551593620) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 548871) (lf 62129856946257) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 34638576115739) (lf 14966907031)) (node (node (lf 647175) (lf 17249067261) (lf 647175) (lf 647175)) (node (lf 252227970163589128) (lf 131953878499386) (lf 252227970163589128) (lf 252227970163589128)) (lf 140750240546976) (lf 139103053766861)) (node (node (lf 6641530511650192507012) (lf 3277107) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3154468903) (lf 3246987285079943315464) (lf 61029808365607)) (node (node (lf 981871590655615122) (lf 10201636888) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661720085) (lf 6376005711) (lf 8389533805))) (node (node (node (lf 73733) (lf 132507057856689) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 17046839422) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 5973286937)) (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 8560118009301034123428) (lf 126458467762266) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 100615985488019) (lf 3162439) (lf 100615985488019) (lf 100615985488019)) (lf 16040583343) (lf 8560226109437932765320) (lf 1071984270166999238)) (node (node (lf 10537361557) (lf 15436128358) (lf 10537361557) (lf 10537361557)) (lf 1499191) (lf 16040845519) (lf 1135039063399415980))) (node (node (node (lf 1630343) (lf 1851570) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 109962437656616) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 423388398255423514)) (node (node (lf 5570256915) (lf 3195157) (lf 5570256915) (lf 5570256915)) (lf 129205167038635) (lf 117111478853827) (lf 51683221241936)) (node (node (lf 119307280507029) (lf 3227987) (lf 119307280507029) (lf 119307280507029)) (lf 16174686381) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 3468267126628559306774) (lf 11275395112) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 855785096552530086) (lf 941365585509941392) (lf 61030076833871))) (node (node (node (lf 630829) (lf 69826438225983) (lf 630829) (lf 630829)) (node (lf 127005875314855) (lf 138550545711156) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 3227941) (lf 46731190542357) (lf 46731190542357)) (lf 7315267629) (lf 127007083520195) (lf 15772475619)) (node (node (lf 50029725442067) (lf 3244399) (lf 50029725442067) (lf 50029725442067)) (lf 12148170915) (lf 7315497029) (lf 131407411962027)) (node (node (lf 10625473221738958618640) (lf 15704580202) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 101717107974313) (lf 414379549934633028) (lf 140203907735759)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129789829200) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 14228267092) (lf 11476983971) (lf 11476983971)) (lf 279256166205571098) (lf 14497136790)) (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 119860189937736) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 1135028616763703500)) (node (node (lf 7822230220957885309060) (lf 3309885) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449468967) (lf 396360752573218824) (lf 495452590436827174)) (node (node (lf 2214830107) (lf 12080685108) (lf 2214830107) (lf 2214830107)) (lf 270245118056103956) (lf 6375989319) (lf 68727060930605))) (node (node (node (lf 1122437) (lf 141303419314353) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 102264782405656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810925) (lf 119311307448473)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034107016) (lf 139652607492186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 14967070879)) (node (node (lf 6715326495144419672198) (lf 3342663) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 62125695672361) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 16107217008) (lf 14832345237) (lf 14832345237)) (lf 34638307581975) (lf 5436465225) (lf 1135039063399170220))) (node (node (node (lf 79791760533807327459983364) (lf 8389492796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 128654135607336) (lf 56628003266595) (lf 56628003266595)) (lf 11732696719070832476190) (lf 122610245001371)) (node (node (lf 12013707411) (lf 3211543) (lf 12013707411) (lf 12013707411)) (lf 129205167022243) (lf 918844288368394372) (lf 51682952740896)) (node (node (lf 119307280507017) (lf 3195229) (lf 119307280507017) (lf 119307280507017)) (lf 3691421747) (lf 981897982156300482) (lf 61030076801067)) (node (node (lf 14966595743) (lf 12214919222) (lf 14966595743) (lf 14966595743)) (lf 855784546461073558) (lf 6107603027) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 69826371108926) (lf 1679505) (lf 1679505)) (node (lf 127005875364007) (lf 116560447045686) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3227943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686315) (lf 13893165251) (lf 15772442787)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282388627) (lf 14832738507) (lf 1071986469458690218)) (node (node (lf 725166411895472272) (lf 16912539772) (lf 725166411895472272) (lf 725166411895472272)) (lf 101717107875993) (lf 121510599237829) (lf 131407411994799)))) (node (node (node (node (lf 1204359) (lf 62129655382064) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 15436226662) (lf 15235113123) (lf 15235113123)) (lf 105015911211163) (lf 729173)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 138551887888456) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 1135028616360984732)) (node (node (lf 30238650327059) (lf 3277119) (lf 30238650327059) (lf 30238650327059)) (lf 11879702695) (lf 119311039013061) (lf 128108608643239)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 99517816152213) (lf 14027448519) (lf 139104396091627))) (node (node (node (lf 1105927) (lf 9445818464107209818288) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 11658900734477227950108) (lf 52233044189259)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 58827831861283) (lf 139653412798566) (lf 58827831861283) (lf 58827831861283)) (lf 5167947843) (lf 17114587295)) (node (node (lf 18143619751945) (lf 3260747) (lf 18143619751945) (lf 18143619751945)) (lf 97318524526761) (lf 12175256455500821782594) (lf 128108608430249)) (node (node (lf 4228128799) (lf 17046741118) (lf 4228128799) (lf 4228128799)) (lf 279253966913847318) (lf 62127843418185) (lf 62129856929871))) (node (node (node (lf 7379382255801213173892) (lf 141304224653533) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 100067638165556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17114325179) (lf 999920078253801626)) (node (node (lf 801725406134829203) (lf 3195163) (lf 801725406134829203) (lf 801725406134829203)) (lf 1053944579064422562) (lf 1630279) (lf 876643)) (node (node (lf 119309428007061) (lf 3342687) (lf 119309428007061) (lf 119309428007061)) (lf 3959873587) (lf 5436448843) (lf 486447590205374506)) (node (node (lf 12819095703) (lf 13422878792) (lf 12819095703) (lf 12819095703)) (lf 3825655861) (lf 6107586579) (lf 110621361574202983892762670))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819243169) (lf 8389369933)) (node (node (lf 117108257235091) (lf 3244331) (lf 117108257235091) (lf 117108257235091)) (lf 15906250925) (lf 8486430125394151096454) (lf 6644342821)) (node (node (lf 102814874558611) (lf 1105925) (lf 102814874558611) (lf 102814874558611)) (lf 1482805) (lf 15906513101) (lf 1941613)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 12416524441) (lf 120960776315076) (lf 140203773452463)))) (node (node (node (node (lf 1597587) (lf 141303419363561) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 16107315312) (lf 29139809902627) (lf 29139809902627)) (lf 104466155389082) (lf 5973385241)) (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 128657088397396) (lf 128104447385737) (lf 128104447385737)) (lf 6644392003) (lf 6376087583)) (node (node (lf 10268893331) (lf 3195205) (lf 10268893331) (lf 10268893331)) (lf 12819226795) (lf 128107668971721) (lf 131407143526599)) (node (node (lf 6241361941) (lf 14228168788) (lf 6241361941) (lf 6241361941)) (lf 101167217918100) (lf 14966972619) (lf 139104127639725))) (node (node (node (lf 581639) (lf 811059) (lf 581639) (lf 581639)) (node (lf 810742502202318980) (lf 139648178307096) (lf 810742502202318980) (lf 810742502202318980)) (lf 34638576148527) (lf 423388948615282762)) (node (node (lf 5570207763) (lf 3244303) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 138554572243056) (lf 102816082665643) (lf 102816082665643)) (lf 5704851525) (lf 6376103969)) (node (node (lf 3246879176145877762056) (lf 3211601) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 132503030849705) (lf 129206509478091) (lf 128108541313192)) (node (node (lf 6375596059) (lf 1187975) (lf 6375596059) (lf 6375596059)) (lf 101717107859607) (lf 114912858317001) (lf 62129856897071))) (node (node (node (lf 630801) (lf 140754468831452) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 119858847760436) (lf 100616656707747) (lf 100616656707747)) (lf 17114325167) (lf 6241869909)) (node (node (lf 29139004465171) (lf 3211553) (lf 29139004465171) (lf 29139004465171)) (lf 4094009387) (lf 12027628456416746422278) (lf 6913024067)) (node (node (lf 7969822186296669536392) (lf 3309933) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 5436448837) (lf 130307900334283)) (node (node (lf 1318945) (lf 14630838362) (lf 1318945) (lf 1318945)) (lf 3825639465) (lf 51132995624981) (lf 132507192090799))) (node (node (node (lf 253969) (lf 1153061708313116862) (lf 253969) (lf 253969)) (node (lf 31338833158153) (lf 116560715481146) (lf 31338833158153) (lf 31338833158153)) (lf 17248493729) (lf 105181121517887267174711324)) (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (lf 3288719403) (lf 44535120453641) (lf 6577225764)) (node (node (lf 120407194820755) (lf 1187845) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834773) (lf 8707854109071898132676) (lf 7315742797)) (node (node (lf 6644097059) (lf 12080783412) (lf 6644097059) (lf 6644097059)) (lf 34638710399003) (lf 120960574849172) (lf 9372026984762365821102))))) (node (node (node (node (node (lf 286739) (lf 62129856946225) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 13422362641) (lf 11476967587) (lf 11476967587)) (lf 34638576050203) (lf 14899937478)) (node (node (lf 385055) (lf 17249067249) (lf 385055) (lf 385055)) (node (lf 252227970163572744) (lf 138550948364346) (lf 252227970163572744) (lf 252227970163572744)) (lf 140750240481440) (lf 139103053766813)) (node (node (lf 7822122132367603810436) (lf 3178813) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243499) (lf 360328107062231048) (lf 61029808136231)) (node (node (lf 981886983952629915) (lf 11274616837) (lf 981886983952629915) (lf 981886983952629915)) (lf 270246767524986916) (lf 7449747535) (lf 7584194637))) (node (node (node (lf 172037) (lf 141303419347153) (lf 172037) (lf 172037)) (node (lf 3020234789) (lf 92369177608216) (lf 3020234789) (lf 3020234789)) (lf 68723570860085) (lf 14564368585)) (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 8560081976655523119240) (lf 128657491050586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 12913288357382577569822)) (node (node (lf 10671546515) (lf 3211591) (lf 10671546515) (lf 10671546515)) (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 1071984270166999206)) (node (node (lf 14832345243) (lf 15704342533) (lf 14832345243) (lf 14832345243)) (lf 34638441930791) (lf 8781650092566125297862) (lf 1080994218401956012))) (node (node (node (lf 1122313) (lf 2072701) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 116559507521576) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 122610379350219)) (node (node (lf 3025491222364862709779) (lf 3227925) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 102816082649251) (lf 117111747289283) (lf 423388948413939744)) (node (node (lf 88520954929289) (lf 3277139) (lf 88520954929289) (lf 88520954929289)) (lf 16174686377) (lf 129206509461699) (lf 59930565173323)) (node (node (lf 10805829787) (lf 12080021511) (lf 10805829787) (lf 10805829787)) (lf 855785096552530070) (lf 1080978823360118928) (lf 61030076833839))) (node (node (node (lf 9887797121271134814212) (lf 8523726942) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 139650057355316) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (lf 4094009381) (lf 13893181639) (lf 15504007363)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 12148170899) (lf 7315628109) (lf 131407411765419)) (node (node (lf 10805829789) (lf 16107044871) (lf 10805829789) (lf 10805829789)) (lf 101717107974297) (lf 414379549934632980) (lf 140203907735727)))) (node (node (node (node (lf 1204357) (lf 62129789829168) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 14630469649) (lf 12013854883) (lf 12013854883)) (lf 270248416591036442) (lf 14899789974)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 126457259802696) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 995415378645057692)) (node (node (lf 1237015) (lf 3162431) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 128106595147973) (lf 56631426072614)) (node (node (lf 1946378261) (lf 12214255621) (lf 1946378261) (lf 1946378261)) (lf 270246767524872212) (lf 7449731143) (lf 8389501005))) (node (node (node (lf 1220741) (lf 9445818464107210014928) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 109961363914776) (lf 95119098552483) (lf 95119098552483)) (lf 68723570810909) (lf 119311240331416)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 128658296356966) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (lf 11215841098488869093392) (lf 58829979623499) (lf 1071983720075411622)) (node (node (lf 990879889489084564) (lf 16912449541) (lf 990879889489084564) (lf 990879889489084564)) (lf 279253966913945638) (lf 62127843434569) (lf 1957999))) (node (node (node (lf 79791760605864921497911300) (lf 8389361724) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 131952670539816) (lf 56628540137507) (lf 56628540137507)) (lf 12819325111) (lf 122060556427466)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (lf 837765199746654370) (lf 954873085387358340) (lf 50583441113120)) (node (node (lf 119309428007063) (lf 3342685) (lf 119309428007063) (lf 119309428007063)) (lf 3959857203) (lf 1053955576194228418) (lf 495455339820105802)) (node (node (lf 10671579287) (lf 12482723847) (lf 10671579287) (lf 10671579287)) (lf 1515577) (lf 5704933443) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 141304358887647) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 6241820749)) (node (node (lf 83418980840616371454885892) (lf 3309863) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11611234469) (lf 127007486173379) (lf 1053968771877191842)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (lf 12416622761) (lf 121510599237781) (lf 140203773485263)))) (node (node (node (node (lf 1335431) (lf 132507192107241) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 15704342545) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 102816351084699) (lf 5973385241)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 139651399532616) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 1826911)) (node (node (lf 10256524826167014998022) (lf 3309887) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819243183) (lf 128107132035269) (lf 131407277777095)) (node (node (lf 4093911069) (lf 13422362629) (lf 4093911069) (lf 4093911069)) (lf 101716973625493) (lf 14966989007) (lf 132507057873101))) (node (node (node (lf 73735) (lf 9445818464106941382832) (lf 73735) (lf 73735)) (node (lf 774711505958748292) (lf 128653061865496) (lf 774711505958748292) (lf 774711505958748292)) (lf 11658900734477227884572) (lf 51133398278219)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 131957099724906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5704818755) (lf 1144036915530023070)) (node (node (lf 3246879176145877778452) (lf 3293515) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 11879702701) (lf 12175328513094859710530) (lf 132506789159081)) (node (node (lf 6375612447) (lf 139271) (lf 6375612447) (lf 6375612447)) (lf 279253416822489110) (lf 7583965261) (lf 62129856929839))) (node (node (node (lf 7379454313395251101828) (lf 140754468831452) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811120685952419553286) (lf 102266661453876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 12819292335) (lf 120960977551514)) (node (node (lf 1220629) (lf 3244315) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 56629748359235) (lf 811075)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405347) (lf 5167996997) (lf 495454789460115498)) (node (node (lf 14966579351) (lf 14227767303) (lf 14966579351) (lf 14966579351)) (lf 3825655849) (lf 12470404363979179180050) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 140754603065566) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 138550679928886) (lf 1384489) (lf 1384489)) (lf 17248542897) (lf 8389369885)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 1646665) (lf 7315431461)) (node (node (lf 120407060603027) (lf 1089543) (lf 120407060603027) (lf 120407060603027)) (lf 31339638579237) (lf 14832738501) (lf 7584194667)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 833265998702641304) (lf 990910679573102740) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597603) (lf 132507192074449) (lf 1597603) (lf 1597603)) (node (lf 2751766563) (lf 16912449553) (lf 2751766563) (lf 2751766563)) (lf 102816283967642) (lf 729161)) (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 131955623329876) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 8523604047)) (node (node (lf 100615985504407) (lf 3227973) (lf 100615985504407) (lf 100615985504407)) (lf 16040452267) (lf 128107668906121) (lf 131407143526567)) (node (node (lf 6241624093) (lf 14630469637) (lf 6241624093) (lf 6241624093)) (lf 828761849185206420) (lf 16040714443) (lf 139104396091597))) (node (node (node (lf 1122439) (lf 679987) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 423388948615282714)) (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (node (lf 129204361732267) (lf 139654083887216) (lf 129204361732267) (lf 129204361732267)) (lf 5704884293) (lf 6376005665)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (lf 16174686383) (lf 120410282221763) (lf 131957033337000)) (node (node (lf 4228112407) (lf 10200743943) (lf 4228112407) (lf 4228112407)) (lf 105015642841239) (lf 132505178595533) (lf 69826572574799))) (node (node (node (lf 368645) (lf 16980476124) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 126455917625396) (lf 127004935774371) (lf 127004935774371)) (lf 17114325151) (lf 6241869901)) (node (node (lf 46731190509587) (lf 3277089) (lf 46731190509587) (lf 46731190509587)) (lf 7315234859) (lf 12027736546106338197510) (lf 6913024035)) (node (node (lf 7969822190145161576584) (lf 3342701) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 92484965266054652776169490) (lf 6241787981) (lf 130307900334251)) (node (node (lf 2214846493) (lf 15435874311) (lf 2214846493) (lf 2214846493)) (lf 3825639449) (lf 46734814781461) (lf 140203907735783))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 2066251531580122365960) (lf 119859250413626) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248428193) (lf 121510733455565)) (node (node (lf 117108525703317) (lf 3244337) (lf 117108525703317) (lf 117108525703317)) (lf 3288719399) (lf 44535120437257) (lf 59380205125668)) (node (node (lf 120409073901723) (lf 1089553) (lf 120409073901723) (lf 120409073901723)) (lf 29140480991253) (lf 1695823) (lf 7315742765)) (node (node (lf 3422904355) (lf 12214255633) (lf 3422904355) (lf 3422904355)) (lf 33539064487979) (lf 14967054535) (lf 9372026984762097385646))))))
set_option maxRecDepth 524288 in
private def p2422890 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12842b584d0989b2224625c85b10b21a2c5ed4c4987160f3c2454c4781a204b2622c3e9188709941554c418fc609a43934c3f87d20f12592cb250a9930f643b887b08be2cba607c4f3181d30ee2bb84ca987313c461b87250c1e1f8c3f0812b014130de00f84f10e4a1cac3f1826e986b15dc2684c3390b21e84581885a9863012409e4c2f8cb2193c30780cf0d0e060a616c1c903aa121a581c687160530ae3f285c1106d30a622d887a984f13a43924c258c52183259ac7e31669308e3988726984308fc1414c1f89d618325dec1ab0af62ef260ec34709052e661ea8b9898370d041564c1984b60aa260bc2050735305612e83c8982713bc3978c118f5e21a2607c7e10e4930363d7886698171ccc4194c09847e1cba603c26b0791300e11f83ae98031dec4d347218c1e1c844224bf38d2e1b225dfc6d1174f08fc3934b8d8dca1c925c4c23f07912e16046844b122b22fc4b389148a0b08fc3884003821e000c282898f07be00a40138b7d0716264c1a58ba5089e0fa41e68987047e2e22282c3df1731000e001898f021e262c1b083e3079214141f0898704ca2dca282c003131e043c4c58b8f08b626cc21d8623004e00944358505027921fe2c28bbe8007043c311898b02262e341ec812f004e00945d389b310fe26bc42d865b027a2dac015802700062fca43fc025004e0f6409e812f17d6266c5b5800383ba25f44ba802313462e144d58b5f132e000c02a898707de0d1c39984890556117443f400396922e241238002970b300c6008b84974f262c5c68ba6980b0fbc5c14ba7804a009c1ec8623021e04f40ee8ba70a0a21aa5d3c029004a10ec1d68487090a0ca41f78ba6971b262c311810f171a26bc4428889136626ac1ec8027004a04f4282886b10ce11043dc87b31326268c4d38bfd86c62c225c6c3d91316188c087897d12ea009c012813d03ba2e344d9888713562fac4cd8c03132e189c5a784e70c1613ac43986b5134602845fe898707de0cec2404c03805600945ba4c018056009426a84eb0a12265a5f5c02b004e2faa5ffc36307352ff61258b88971b262c4318025004e0f64311813d03ba211c087802911161414435843b075a2e345fdc3ef17f30d1c24045058056009c01286970d7e1af42f5899b0c16183c31384d50a09230e04688a111852fde213840a97eb16e43664bf38bd6266a5f8c8430ed92fbe0c0865897db20fc2f44beb8ce217aa5f4c5b917cf1a5c3664be5863e10625f1c6970c112f863e6886697bf0f6409e4bdd8d3e21b25edc79f17792f6622d8b8e97af1ee45eac6d30e112f4e369870e974b113c5d24bd184ca1c9a5e7c6b3179b1fcc43b45058a0a265a5e5c4eb0e492f263e78868978f0c840504bc589aa1c225e1c62302792f0634f86cd177f161c4334bbd8f4201ea5ddc355075d234e4b788d297731a5c4354bb7804e009409e4bb590d616444344bb38d6602825d8c08d02de22ec46ac97111a92ebe1b4841a8a7314e42554bad90ce0c3c2254bab887621aa5d4c34709112e9e13f8986974b0da41e34ba38db61c2a5d0c6a90a9219625cfc4c70be92e7634b886697371f7c43c4b518056009c5a84b998052009c5cbc34d07152e5622a8adc97271a6c4354b918d2e182a5c7c36107c60f1a5c6c283130d2e2e5bd898a971300a40128282970f1ab43074b85969e265a5c1c347091521fe4be897510fe1acc35a80a090ff25f44ba860f09e61c8c050845f10fd2e062a5865896ff0d1c1554b7d869e2dee014802707152de61b083e507912dde3dc886896eb16e42864b7396d6268a5b8c6ab0c1d2dbe330884e96db13643844b6b805600a45b4c6d30df92d9e1b6836b00412d964b688ec96c70d2c4204b61910a215a5afc4eb169d000e4bd802b004a000c4b9808d117a225c49484df0a112d7641d86fc96b713ac3954b59805200941434b5792da24a25aac6db10812d4e3e1886896a317342f44b4f8c4e18325a6c7df106d2d26015802516912d2e4428858969314242c1850c968f0d3c2138386968b12f437e4b438da61bea5a0c78b0f1a019a59fc5cd10812c962b68b2485fb0bf415b4b3d925e25bc48d4b2f8b462cba59dc7f50b46028259cc2cd0ee52cde36a87770ea12cd63f080a096671f5c3b94b318daa1dec3a74b2f864a0282254c4a9165b1ba40104b2b82f206040bf8b2b00420b04163807b0a760282595c17902fe14fc2a2807b057a0282594c6d50ead2c9e2b782f100f52c962b7885696470af420e4b2188d2119c0504b1f8fca220c43b4b1d8eee1be258dc8b901192c663d8880c962f035c2f34b1588d21ad44404b13883607643294b118302194a587c45308352c3626a85a69617092c1d74b098dca2112583c89100192c1607085e695d300341158ae896071a1403d4b0186de0dc40104aff8fe21fbc0504afd91762bee0338af9912622ba57bc7b10e152bd6446800c95e71bac2a5877095e31dcc577c6eb0dda0082576c0e915d70034574c067111a25bc4564ae595ca22e2573c92f15cb25bc49d4ae38f3a1e6c03d4ae18a922b7e357864e95bb0d8c20d4ac790862b1a56dc44110d12b66275860695af15142554ad5849e0944569c00d011a22444b888ba95a3224c567c8bb01192b3625184a10ed52b2e1f6815e9593048c3064ac784ca1caa562c1010bf52b0e0c1800f00f5) (ReplayFast.packedGroup 6 0x8a4113821f192a32746518c9f80da01ac64f4ca38e1a27e411489fd1432086436a8093011e26f403680690d1e32a4323854f094a0e841b08c470c1d32764fa89f913fa18443138a090092286436a8cad0be217bc6518a21193a31ec37c8a1d0eea32d64448860993b12ec2588c9c99471b543bd884b0df2158c2588ca2995b286436a83a1195a28843bd884b0df2196c659c4ad0bf932b650c86d5195a12b42f68cb18df232be3ba885e995b024c03685fd194e1a042a84cab8ef62132654c9f90742329e4de898110860d941b383610042280425584d509e22854652c24b0e1d32761e789b912fa028c2fe80d7027a32740f18aea993b0f3c64e813899470f3c4dc897d0146212c32d86770bfa019c06b88ad0272223c446800d193b0f8c0888a00992b1c344fc822913fa087c113821914321b5430889b912fa028c64e8a210ef61be42568ca313ea0f8464a86271412012425d84b1112e212c033865b115a17f41cd888f01ae0d844468139140204440064c95992a328e3158629141231545064c9d8e1a27e411489fd043e089c10c8611143226e44be80a3193a27d431586291412283425e8c990746035c2f585e90ce632862e785d115d5327638689f9045227f410c8c9d00da01ac1d185ef193f216c42f88890f4d3276097822913fa086464a4c9b86ca0d9c0104c998daa1df425f86f8992b01a44c0839b07460d9c0834c8d8daa1be42f585e50efa173c44ec9b912fa028c06d80e515d5225e33b884a8e1b1c3450a8897143231ec50e889d0daa1be405980b10eea1dec41c8889144131ee36a8b1c913b1b5439986f90eee287244bc70d142a086450c80b1015a227450e8897140209945f3c3e905452c1e21d83cc912f1bdc2568a1504ee1b5430889b912fa225c58383cf18f6282462a84b10b72283440a880d0c522f9c3db89f503e20954088800d11d632264b8889098f702cc056873518f52f9e17086110dee1b544dc897d0146315425d84b10b72283440686290f6a1ecc3db89f5144a3234089843b011a22e444788ad00ce078c5f34b07821e1bdc10c89b912fa02c405680a305460ab438d87350c1e282434b84bb0b721b343628815101a06cc0cc82e106061ed45a648978dee285413b82190daa26e44be80b1015a2c1c63382ad0e6a282462a85b9141a205431482e113ea0f641d9834d112d319e1e783b3069a3222583c6f7142a09dc10c8611137225f405880ad014608fc0f882a705461cd41e78a0918aa12ec2dc8a0d102a203431482e1060627d412a88e9111e22b44708067045a038c0f181369127224c25b8b0697cf1ebc4048be711012d3657e808c91cf0b8440a489d84321c3450a80b1015a1ccc1538265140228644738a250dee1b5405980b1113a2d343d78889106d2d363a8874f10ce21a456d88f985b607cc18388a1856e12442ab869f0d3623e429a88a11271227650c86f70daa25f405980b1014601b40358a210f56212c42686771066158c17387af00ce1d444348adb116a07cc18382b7113a23da473c0b3016201b403587df169a1eac419489783ea0d541ac822d11c2223c44688f1001a12443a78c670ea91c3650c86d50e1a28743bb87b104ee086430889b912fa02c405680a30df21c2c384880d101e08fc0f8848f0aba13e42c182e10546225c1e789fd045a0fcc1f288e111c6239c4fa8a01111e224c44e8c87111a2294490800d009e130406d8138912f26e44be80b1015a028c3858709101a08fc247855d09f2160c15183cf112e224c44888af123a003403384c106a6037c2e88389033e179a44bc9b9124e1372386c21914321b543868c9513fa088c1158887144a1f0c13b89b912fa02c405680a30e161c2411f82a70e6e282426b84d910ce21a418581c3011a22ec45e8893112e2244479893111da003412983530882210415b85d5192f1d5c3a8855b0a69325650c83ef0daa02c405682a3047e1c2c3e1888714491c3650c870d0eea324e3bd88591441324605880af07aa316a647c0e307111c3650c86d50df21c34645c3cf190b02c4057848a98ff116c43c470d94321b5410c84ad0e1a282425e8a0d096202c40568c7f054608fc38587af0f861f1c3e28a250c5227d443c843b191a116c5004c7f94321b5410c84ad0e1a282425e8a0d096202cc058806d00d632143d787c30f8e1f1441a8a250f5631fc31489f510f210ec6458c8d937225f405183af076a07d41ac811315a531fe3e283e9140231fc21d83ef07ea27f44fa834d190e0ec263fc7c318fe2892642c6110e121c2c27d84d90c5227d46428c8b87d22802642cc87190a32261f789fc990f26e44be80a30222044c56a4c85869a26e44be80a3076204ec09c81b501b22b52386c0b3016202b439b8837054e14943d7823f09aa1c32641c2a70f5e320611f870a98ff1ebc3d88879110628725a6c0b30162220c5a64c7d8eee315263dc4eb0a4931e639a872498ef1a5c3294c75915a019a639c709142931a634b869b18d131c6213884e98df11542434c6d8ce2212a635c3e113f12b4656888ae98d3193c5084c6786120ada632c86918c710ec20c4c61895a149257ac88f15e9317e3bd884a98b7316c5004c5d81ce179a62dc45b09113166073838898af1de44254c55897a1be2629c86910d616443508c51811a1f44460895312d124be4b7892e989f)) (q (ReplayFast.packedGroup 6 0x1a6c32d86271412351c4448d789a8f351c5124d7f8f86219a6bec44110d535ce4478d73140a35ec442887b087635dc0878cbb140135ee6a18d77140135e669b8a1c9aef22146144d75816202bc21d84889ae7223c22a8d719ac221ea6b7c5b90d9d35b61b188449ad700740c08cca9ad3358c5804d61910e35826b3c65b109535864428d609acb043c1d84d638a962bcc20b86589ac3288450e8d5f8cb634fa6aec7850df1356e11489f89ab3086437d4d57816202bc2408873091535564fa810107e205826a9c8430835354621d84551a9f32ec5024d4d94321f6441a4d4b8fbe1f6450a86db1431329e39886d31429223e653888f144a1a5c6a34d4990961ebc3ba88349a8f02c40578ca910d5350604789bd028603240964ca7911e024c04786b70c92191c6a08a01194e288451286970cb6351c239809100d6219c435884b0f5e11043ba8a0508361074421836f0ed60b426a3c88f144a1a5c05880af10d6351621d84809a8702bc05683cf07aa0f644fe89f50c5204040b04d41911e329c5108a250d2e196c05880af0126023c435884f08761adc240864907c627f42138baf140934fe3c2884a9a7b0d844fe4d3b889e2812686ca1916122852653cd0d0126023c34086b6911f01a403686ab0d2602c4057888f110a122a57ec36b1089223e686865b0d2e329c50e8d3714122bf444783e918922d3c09483b9108a2cb439d4c4989d61cea58dc7b10db61c2257ecca7143a196c6868697016602bc05686270a5614a425685f309aa18142758159142a1b4c4fa86230e121be440286c4911f329c50e865b1a1a1a5c69b8a090c4e196c34b8ca7143a3434034806d0d561a4c69b8a09140234ec4fa86230d8a1b2444285b10b6e078c0f0888f09aa143c27585fb01ae28544dc897d016202bc051873b0da60fbc38789fd04a20d34624808d04562bf2447ca01137225f405980ad0146023c4de8b4f0a46311c25688450da231ec37c8a190f1220145848067142a22b4385888f04a22c6a69dc65b0d2e329c50e8d0d00d201b43558693079e34dc5048a01016602c405780ad012626f44c08d3b169e148c087811d095a1314010854d18f6286437688450696084c1d88771087621542434d3b89d634e61fa873a96731bb459c4d378b72187c3624d35869a0e1a699c369083134c63ba88589a5f13546714d2381ae348a696c3af0e1610ec695c7af10f134a607d83a09a4f048c6124d2586a617544204d23895a17ea690ccf1108934661148b42994f024c03686ab00d21a4c4418ce70aa2286450880b3016202bc6908d13106a21e43ba843b08b611542458a01140a0f3c36a83551a32285439989f907621bec37c810f0e1a08a4256860d13fa1c4c65388449a330d5436a83cf1a460fd41f789f513fa34643e283af076221042e98c869a472c2c4fc4d218d5601a40368693110602c40578d1f90ea121a68cc34f079e26e44be80a30e6e0fa41fa8a09140227d438587091082135c26c85d5190e2b5421f83b09a1b01b40348d0d0d561a3a686ccf5141a1a5c0368069144a1a3c32386491a1a287468b8795016602c468c8c0c9a3b08a437e4c0d981a20d268ccd190f2a0244035881d0ede1dac10a8843059e346e5d5841a9a3330346894d179432289432d89b912fa028c433886b0f5e0c3c3e487c3142a185436481b5011a22e444788ad1a261cc450486d5193212f45a28c550bd60ba40ca80669a2702cc058883710aa20ca686ca2500da01a434786470cb63434500869719c2344c50c4d15981a1daa689ca250d2e02440358d130dca21141b4836b059e30343b94d13944a1a5c688cd0b142934365128a0d0d2e3432687c7750df134361d280b1015e02444de8d0b142a340c50484eb10ce21ac3d787b30876110450c8a050dca2ce4397872509020a541374d0b8f72219a684c0e70715341e3698d0584961c2a681c6130b721b12680c795100133fe05780ad19fb048c1f5815e98bb187462e4cf9815e02b41e783df19f133ee372876a99f327d467bc12302bd33d603680690d2933ce1a6884099e3006c00e86ee99df092c4fc4ced894e128c2924b2d937a26043738b2c98b702c405783cf07b2316a675c229071d33a626a852298fb1b5463e4ce7816602c43ec87951069339625e85e499c71ebc3844ce18f66219a66fc6d519bb1ddc37d4cdb8d2e1ebc43b4cd9968a282266bc1c10d9933560f086cc99a709ac3974cd184d61caa667c5cd199b19742f34cc58b9a179a649ccc514321dec3bb8a21143a22246494ccb8a9e1962649c77519262862664c88310b1331e4418856998b1c3450c8cc38daa1bea660c6ef108932fe3e18708997b12f45ba4cbb86aa0ec265cc5b9101932de2dc8814995b02c40568265054532a621d8486993f1f0c3854c9d8cb617f264ac4bb0df1323634b864e911b0d74420470d8e1a27e411489fd192a0fc464a870d13f2087c11382290432286464e8a0d111a28845f9c77b18d9223610c870d13f208a4113821f192a327450689f514321844049806d00d2260464f80d7020e007405a80cb0a9e32644dc897d0146323425b800d111a223c45680670ce6078c2f385cd14222fcc32c4c8d8daa1be464687751947196c42f4c9f94321c344fc82190452089c10f8c95193a28344fa8611194612b4646865b193d328e38689f90432) (ReplayFast.packedGroup 6 0x1a0444786070c5e283430a83b9143a196c6308d169a8331cc6868a25111e023c4c089bd0f86350450c4c61816602b441d8ca718c2179268bcc731a1a28943408a0d0246285444786070c5e13dc1dc8a1d1372028c384870b1a96345c350869f10d20c2c046870d117a1bf44b6848f125213726a5cc73111e04a40478981137a35065778dc49a1b0ee450e888f1a1a220c6d28877142a352c43b87af10f6116c50087091a8213546d5c10f0c1d343651083b9143a196c68687d91ae3317c50c4d61803a033c6654d0d911e358267ac7df0e43221c43b43b998e60ee43408d5f14410ee66868d811ae231cc67a83b90e42210c4478091011e26044de8aef1b5611bc0c086590ed2107a6d5c6e5142a1b444478dbb0c1e13546d54dbb9402223c0878d409ae333d41dc8a010e4236ec6e88d71144937466e688689b9f1da42104dcd8f721ecc50a86e5143136ee4218c73012201ac4c089bd087636ec5128441140a106c20c81811b93085457782d09b7710ec4478c2f910a21ea0a7c43b140202c40578441140a12040a78d988e431c84422888f18e6183c08783b9140233d468680b1015e023c4de834b188e053c617836313fa0f546bacd45076135c64478d70985f2804307810f01a226f40478c47029e35d4617854b1b0135d61a58981137a2c040108a0506ca27f41ea83b1088235d46d8c88514491c865068d0d0c2213546d887209b5f023c0348da981a6060a390c4d519ea28346868611111e196c39084e31b5d1c8650a84d5137a024c27a862b13ea1c8441d8c5d1b751c8638487af0f720efe6d48a24877331cc67a8d0d111e0ee439083bf1b921d5e25286591b8e21121dfc88f18e634345068cf50772285439088030122023c049860f024627d46e68a190ff61b6c3d8884506960da41df8361140a30bc44089fd0a5a28941ef80e70eae2ddc1fd83889b9b023c4c089bd1b89372e07385ea9b932d9c4224721930226f4390860f02522bbc6c047218da2285426a87090f7235dc51243b998e6223c049806d0772048c30784f116ce1c8442286590dca153a5b3c981137a2d9a390c1231b8e1c841f583c89b8f023c034836906da060a1dccd0d111e02c4057862f09d6183c0948b2d108a0efc1dc84809b8b2114307812906d20dac617854b0041370e00e84f1025a183a688c7e910ed34364478981137a196c6868a211a22182c0948dc313fa0d8462b8da31431370e3058129144226044de8c5718e228645028aef1b830da44224dbf847e30fa6dec7751b6f1ebc3b64afd930226f42788b2d15fa00826cdc7af101934466868a21111e196c6888d9b142a181c2788a0118ae28643728db707aa36ee6da89fc9b7312f42f54db798ae2864372810f140226044de8db513fa31c41a68a0507622c0421d84191b320b3408e80209b6b26044de8c9b1089366e688888f0c0e366c5128db30f5e35866b088769b6713545ea4d9b89aa280405880af0f721c444348adb049610ec50289f91b3234f61fa84809a23223c3054d0d911e182c6888a250cb6223c6398681141a185468681230252181c4fa84d51b3634f450a8db189d636be50485b91b5b12f42814d3d8f721c2441d85e7108a039c69e4d9b8da22cb46cd8a149ab712046a8c43b10d134365008d11144a223c05880af0122023c4c089bd0c0e34341e783d707b20f544fc89f513fa0474240846f17fe0d8c1188845094e0082686ca01021e31cc3408a0d0c2a35441d8834b10d22ddc3d98d0c9aa328040878c730d02283405880af0cb610ec2208a050902366408e8d5b1aa20eca6ccc08f137a35ee0968c471ae7033c20d4d5b930226f408e83f513f2092c50a84f1165a2c044224d11911e31cc303860b021e34440918d41140135464c089bd069620fc1a685e713fa035c42283a1094e082c0104d41910a21ec6458d509a23043c26a808f137a024c03689f51aee280409683d9003a033c32c854f110a21dc43d87af0fd210ec50a83b1107a1c22639c06900da1a3c6cc865b111e28446398d73143a344451280b1015a26044de806d1af6181c3058dad142a2b6427884cd0bf6035c0648b2d004221141a5820f06d60d941048d4113fa0a8c6ad838a9b5b223c639865b142236646b98a1d1a22289430384d50da636ae38487af1b53221443b4da395de2112688c69b1a221a6c69b8ad9141135ce6cc8c731422223c6d18da5144a1a6c30384eb1ae5369e114838a9b4b220c3ef88769b47368c4448d989b4728546cc8a11111e368c51288770f5e1b4c639888f1b061c226d1c69b10ce368605980b10f5e1f0c41a87951431340605980b10122024c6898d011071367e05980b10eea1dec41987d71431367612f87269b371ee43844d9980d201b43494d9780920a0a67ccd4319f228026cac0490a11364e4448a1c9b231a6c69b4d8f8f7236126c6c5b90a05362e58082ce9b1318642f24d8786ce21126c2c69b10cd360e26a86069b0328643bb870d198535e645e808c9a9f10146a3c74b10811b8e371884098e72844034806d0d1e1a4c3148d471af228944fa888f0cb631cc50e86110c4e28243078d7b0b72135444286cf0a1621ec099843b1aee11546a78a0098e735e4512888f1106183c43b84d50f5e1f7c6a58c729af31a6c3138d73941202c4057865b1a6e21ac50e843b1112121a6a3cd73144a))) (q (q (ReplayFast.packedGroup 6 0x1b4c27b82771c2a1e1c3c48de717ae08fc12884d50546086437e84ad091e1304291891f0b5225b440988ff065d38c64428aa11c1b1e1470c4bf99b4627645fc8e0d1c5f35ec2424e2d8f0a203c715c329090538a660e8a9e9c3b014431589d9141a2674241848506760d040f580a100f6139c2de8523098630d42bc885c97f3368c70e89d91c1a38a454f8bf91af707246bd4e299546200c3dc8e2b1c522a82715cda313b228344ce8d73025a073c0eb81c910ce120434d834115322c0c3294d7386e235ca714c8471115389e34b86069c1b1b4c4ec899d0c56014408e8e0d153e0d1c39b82ad05560864102802109c6389629384ad0df9388e3dc8e149c3f1ee470f4e0d9c3a38345514e2189c6181a706c62b1c19387e3c28e149c3b27645068e1d10f221ec3598b210632120a70ecda314da1b4c27b8887110a2a7c55087850df6086470d87af101e1c2c19482ff047e37ac1524e1b9c22220270cce131c2b1b4c37d880f0e16086470a4e178d56220270ac329047e0a8a708c8851542221c7088a9e9c271ebc4408e118d562a64707c6611a7d38363dc88670d2e181c705c4d517ad38260e381a303d9381e1578b369c0b2ffc52d4e038f0a2132700c293091137fe27686069bf719844254da387d20da41e28265153627645068261174a04ac05086d3047e37ec5518da30e1537f62a384aa9b4727641f48369078a2e94094899d04ca2a6c3e18da3153937ee4ec8a0d0d6622043d78aff0e161b6c54e4df98a7a151c03d802102ea106a6fbc315090137d60468d41114537ce3ba88148f4b1dd43b647a38f4601e43d24df1865e02346a088fa9bd722145508887153e1ebc5458a0b13ae37ac523873515361b4c3c286fb0df21c24406880f091e160c170832f1bdf13746f6c8fb124b25bc4924deb8f5e092c54d87e9153a1e1436a880f04f21bea6f4c6fb0e021b5c2604de78da61ee43854de584ca0f126f1c3550882102a6f0c26b0799377e03b80750f4d377633b884f032e1b22668c6e919a1376e345868900f537662dc87b10ef220326ebc459023e0f1a6eac5750b89374e3698c54978f010c5e34dd18fce119c43c4dc9805e00cc2fd4dc78c2637162e68ce49b770d3c1a68a68964302845908d8a9b3f11b46c5c6b510f5359643d8d4b83aa183a6a1c6d30daa2aba6a0c96f1171345e250854e9a1b00bc01985fc995311544404c9b8e62367a4b0c96f12c1322e1a7838698e722146454c6b88ca0f3257ec23f0e1d2b664c089bd1935223e6e38b67094a19621dcc6d31a39053e0a783b88eaf189c56c43b9911e1d5c6868a2514420ee450e8c7300d201b432d869510961dd41e780b3016202bc240843b089e21a450287af18e220cc4fe836115fa0e7450a81010e6631ac4fa488f8eae32a444786110c16048c31189f49953288432d8d0d144a212c3ba8ca90eae31cc034806d0d2a345c50a8afd13fa31c45028369089e106c20c8181108a02440358981137a372257ec0b1015e02440358981137a0d841f18481073a10ec07d88690f5e1f0c50c8aef15f9345e32d8d0d144a212c3ba83b9143a223c05980b1015e345c5028c7113fa0d841f18481073a10ec06b85ef020221a43058ad913ea1ebc0878a09027220cc024873313f1345e3ba8c7306d2113c20d864b03021dec6cf8b2d143220743b54ca99a1a289451083b9143a02cc05880af0cb632a23abcd0d144a28841dc8a1d0cb61d5c689c0b3016202bc654c84b0eea20d43d78ca910d11d5e51087570772287432d884b0eea31cc048806b130226f43bd8d9f143220743728afc9a0310ec6b247579a1a289451083b9111e196c50a87571096213c1758a01088228142238449087626e4051897d0da61e3c68087cd10ca023445d88b912e225bc457893b00ce065c36586c90c3e16ea680c0b1015e1204500870b0e12092c26a89f90c1e0fd46cc4c538db61f0c68247578eae043c50a8d0d144a2884639888f012201ac0348981137a024c036865b0c1e182c34a862709ea129c42588690eea1ebc3e18afd14311d5e50a8a011a1a28945108c73012201ac0348981137a01b432d86951a86212c43483b507621dd43d787c304960d2c1a68a1913f227f41f78afd073a03ec577471d81f60e720a7cc731a1a28941dc8a1d111e02c4057875714021c74303860f021e053c6808c53079e22242454c538e0626e4051809300da21a41da83b10f5e0c3411f835518a61cbc50287411ad62cb2680c3b9143a34345128a01111e1c74303860f029e222450a8a251b4221a2653c34d07aa0ec238ecd0d0772287438e8c73144a223c04880931a261ebc4008795194e22246804ca7942a13544de80930e121b446538adb108a13d46b18a049a27285426a8d1310aa345a689c0b301623186444883495fb21143b5876d0a96084c6c5471d98e6223c048806b130226f4049806d09e21c744228b011b5e19642a787950fae1db410982ce8eaf0ee450e888f15fa183c305875709e22d9c422871d8e261c74689475798e6223c4de809318c218ac27a84a70ead31861dc8a1d142a135463986810c5e138c2888b671a2621143d786d10e112bf668683b9143a04a463084d515fa222450a8a251a2f36845ea4c61824604a463986810772287444786070c5e318459687310e560f044224c61825228546a0812318e6) (ReplayFast.packedGroup 6 0x1e144064be38d2e1aac69b8aff8cc22a62490c1cd0911224634d8ce089532f8c1e783ef14b6368c536834d04ee13dc1fa84a911222a8c4908a9b0e6a13ac6968aff06760d04148872b10861b943748e3e95ff283457f88430e5608fc7164d259b560eca490cd2d04ee368c5368be3079e0fd41f78a5b0952248454f83471a49354e24c87089a4b13dc51886231c3a2244551834d1aa628c44ec8a0b1336275c506899d090e2bfc0ee8b01091a34941d68868924334b413b8da314da13dc5f183cf07de296c254889115460d346a9825111222a8c505899b13ae1b4c5eb8deb1242393455049218f0a213437c842d091e2482696c2771b4629b427b8be3079e0fd41f78a5b09522244551834d141a1ebc6968a9b09d61cd439687250522210c57f4d2d8f5e13dc505899b0f861ee454e8a9f068e1cdc41887750f2a2a843698d7b1081349609d8137009e03644528c899912003257fce15090d2486407880d065e157448184c112a62482448c34d1a562764505899b13ae283443c887b0d6a1acc3558aff16422a6454e82fb0fce1fd454f8a9b0db634b41278b551a4a1c242e9800d112a22444b6897111fe249c26e85b1101a204c172832e9bdf03640634d5387661c4408784d51c192ece34b860e95f3198462b4929865e019c57c88fc89532ecc5f183cf1b4629b41f78a5b08f60d341fa84f713b2282c4eb84a9153e221c4448aa3154237bc43488671b0a111c22486970d3e2a6404688bd12da24a470d8a9b09d6183c0878d73076604b411f817f1aa61caa70dc6d30e12210424c84dc9bdf13dc505899b0f5e37bc54d84eb0e4a1b443728841153a1dec6bd4def8f5e13dc4ec8a0b1336275c506899d0da61f343e787c310822a746bd87750f1e1e4441985c30b822fc416582c5014201ec0d8818b16992fc65f884189af7213442586f9085e10b433a849317cb019c26088b1123f25b448f44a997662f8c1e78da314da0fbc52d834d07ea13dc13b89d91416275c4ce8def1546386c70c8d85153239345f28b9d1bd62a6c2758d7b0c1e08fc6b9872b025a12a40e786589bd7379c1288dea97cb386c27b82771416275c17d8deb153613ac131872b0e5a210c5f24deb9bd62f5a726cd8515322764506899d0eea1ddc54e8e4d058a2e74581864f1656194a726c41915e62c0270dc7af0f721ecc54d8a9d1c2313ac5c64def879e368c53683ef14b60d3413b8a0b1336221455087851c361ebc426880f101a10bc21685b700ce22bc4b888fd065e35a618082ff075d2ece39b8a9f0e6a2a6c5f18da314da0fbc52d83f509ee09dc4ec8a0b13ae26745d98aa31bce2f5c3dc825109aa361454c8deb0eea1ddc54e8b9d0c1e35cc09681cf1ad2106a6f5c6d316861be4407880d0456123c19785b11bdd2ece39a8a9b0da6368c53684f713b228347088bb30f5e1c2c1288dea9c231cd454d86d31b4629b427b82fb1c2222043d78deb0e1524764b8891c9c9721645504e498eee2a72723c0cb034a042a722c2070475390e0ee84809c83083c10684189c7f0b4420c4e3d89aa1c9271dc65b0d9138e617784189c6f1fa44404e2f8f5e2202716c3b3021e38365ce860e9af7276450683b3021e183c71c8b9d15452f8e4ec8be3153613ac39a8a0d1af638345518e2d0c1e1a5c24183471c762a7a716cd7b13b22f8c54d87351b4613ac241833b1c5a38ba6bdc9d917c62a6c2758735141a35ec1a3833b153e38dc30786971c722a8c71dcb9d19c21ebc5c68a9c9c7321bc5d94e379af60cec5f18a9b0e6a13ac6d18a6d13b2043c7168a3107b235cc09681cf0836210c1a5872b1c6308fc1d94e2d93b228343158051024214a405085970c0d35ee5f18a9b0e6a13ac4ec8a0d1c5a2a8c7188d7b141a389442187251c6b183c3d78b9c9af728344ec8be3153638c46d18d7a9c631cd4275862b00a20aac29482630c1a181c0908597014138b65f18a9b0e6a13ac4ec8a0d1c5a38d471888430e4a21bc3074e359b4627646bdcd7b090138b639a84eb0c5601441558263176621bc3034e1d849e1b7c3854e199006222a48ac7bb0f7a023448a844c97c727645068be31c1a2a8c71487b91c5a2a8424183291a62203a70ace090835383643c887b0b4a2c845fcc33b09052f8e70e8bf91b4629b45f18e0d1546385454f83471c3138ce34d8d7e9c3328c431189d91416275c506899d09ee38942408b0103ba138c5e0860f0d2e219c43586cd0d921f3c224855f15cb16ec572808c9c2b1b4c506899d0f72379c11f8e1506520d0440787750f0a38cc5504e15941a267415282190df61ddc54e8e2509020d8c1b78e090476384e162841c9c1b1b4c4ec8a0d110e221454f8aa10f0a1bec10c8e0d054a08fc709870a9c1b0ca419d880f0f5e2ece58a8bb311012f8e506899d0e6e2a7c7068aa30f72379c5eb823f09aa2f8c28f888b1c2a1dd470c83411c67217c5818d851531387e16684189c330a8c2408e251c120d8c1b7841d05de08ea5f1caa317c6219a706c737153e27644ce888515421e147068e311c3e147c70c4e31941a389620d8e09090138361508e0c9c3f2c04271860c9c3b2fe4315805102be07a47128e1d154238a470f8e0d15453896315805102be11fc718873705560ab411f82190da61c3c26a8e249c6318ac028815f08fe368c5368a0b13362a7c7188aa30f72)) (q (ReplayFast.packedGroup 6 0xfc0294055807e015217ec2d905f907b605781ec965f0114597412d808204b2137c04304dd132e01984ca821b00bc086423d806208f2139c04304e509d6021827484e3010c13844d180661342266c0330999134e01984d2847700c411d4237806208da11cc031047138260578e089c8f00bc7234d178ad6345a627c033189d39a61b48de49ccf01440af4e658f6621a2729c5490c9d38162a48770966b16f42914af18d52193a148c29113b228342288453014226747028af11ca60d1c59a8733106e17042ca85970e5a1c9412f86e70042183c303811d0c5d398e279872e9cc31e5442c4e5f8a921daa72ec1eb0915396e2d28597106d39664188599107138161488455154610ec43482911ca622245508af10e6628344ec845308e611440508c0f05221154551844f14da282c4cd89d70da21b9454e87cb0ef61bec5f18219115a3812729ca9f05221154551843b1ca621a272bc5490dca1fac3b54e539ca62bc272ac6e50e5d394e148845515461ecc54e86e513b22834228845301421ecc54e87af087621ac34d8a991742152420a877295e30a4454d845515462764506845108a6028421d899d10d221ac3d787c30d362a7454c8549174210540c08af09ca31a846f84e2d89d6183a712c28d0a49368e0e7860e95a3111c43448bd80a2058245dc23f09aa1caa45cc7610cad22be0d18484915b393c3e4808d117625c44578e250f061e0403344a983a6106a148c8b9141a26741488a9f068e38b414884a915162b441fa8a3107de296c6d18a6d079e22b445e4e4b81b204da456c8ad153d38b65508487177b21645de885a95df1e5c3cc807a852312a45458ad107ea0fbc52d8da314da0f3c45c827705222bba715c775101d38a657188589a830b1420c429189522a2c56883f51462189445e88b90f5e1ee43d98a9b153a1b946a0829f05221c9a6a0c48703ba16e47164b41833a213a568c8b915a238a2590cd4101192b462548a8b117216e45688e2b10252b466d18a6d09522a2c30f85b91642296c45e88b91416266c4eb8a0d133a1ebc3e087b90f7e1ecc54d8a9d0dca2d041948341102a1dd43b58ad11542217424281ab0ada2c0c3474ad197c6393c5684b41891207747164b21917a22e44ec8a0d133a120c242832906760d04409881515ba1ebc3dc87b30eea071c0d18a9b153a028403d86e50a7a1daa580c2f105a122f62548a8b154622f41fa83ef14b6368c53683cf117234ac4ec8a0d04ee2bbc54f887b1ba21acc5904aef869a28c4505899b0b722034409877505ca35a419788fd12e222bc72588ed168122f62548a8b1172120c2428329068e077454f861f0b72204c36687af0d2e21f245ccda314da12a454588bd153e221c4448aa315422bbc1e783f507de28c452d88ad915a393c5f18a0b1336275c580886910ce111c34f88b896030d3430f8be31ca62c0434f85870b1e1b142858849026a0e22580c34d1bf2393c505899b13ae22e604688bb12e222bc72848ad97c6282c4cd89d71c4a22b44b788b9160221a443384470d3e0232580c99b1416187c71288ad12de22e4425834d17c6275c3d78e531bf21b0c04687cd0b1e1f2454d850b153a1ccc37281331c621c9a577cda314da22f454f88871546222455084a91516187c5f183471416266c4eb8e5510d2219c223869f011a22ec4b888af15de296c1a683d51c9e3894580884f085a019c2b0848103ba1b3a580c6751092019c174838695df0d1c6d18a6d13b228341b18bfb15de2b7420c831f038e2c043bd80a10fb62a7272acda314da22f454f88871546222455084a91516187c1a387af15de296c7218e538c3e393c1a683d51bf22f8c505899b13ae2f0404688bb12e222bc7128e518f1e1e440334e4f8cee3936217884e9c4b2134425842f085a19d40334df9861e0c341d74be388922cae350886a95df0d1c6d18a6d13b228344ce836317f607745e08b010eea1dec54e8bf11c4a2b7416282cd059607a40508df90ed62bbc065839c96030d8c4ec8a0b13ae28344ce884b0cb619d43308a991c4a2b7420c81e916560604157864f0d2e1aa443580a1088e112416582c7011a2a7401088bb0daa12344b88755126214d2568cad1168122f65f184a915162c041fa8a311b4629b41f788bd14b523b6071842f071122f643186251006222c2dc88bd1c9a203245ec5b9069a0f3c50589d70f5e1f043dc87bf0f662a6c54e86e51c5a078404688bd12da23b472787270e4a08fc26a83b30266142a727ca9b069a0f3c13b89d7052a1cbc26a850b026604d41d9838b044609525f1cbe3154538561a683d51c1b10bc6f5884e9bef0ca47214deb833a0e22580cbe3154638342548a8b1c2a2a8430f85b91c9e2764506899d0f5e1ee43d98a9b153a1b943928e2d0e4e13cc27881dd1c8237dc0508b011bd538362548a8b17c62a8c70a8aa10c3e16e47068e4f901a204c3ba832909020774651cca30d9d38363dc8a9b0f662a7437287af09522a2c30f85b913b228344ce8e2d03ba1204194833b05262054397877509e613c45f880a1160238326f5cdeb083538b64ec8a0d133a1b3436786970d36196c54c864f0ca6152c5958b01083122d603389531169386641d86f89c2b2f8c4238e189c1b106c1668deb82f600825f1c88517c62a826bdc77910992f8e2548a8b0b722f8c44087af1a5b) (q (ReplayFast.packedGroup 6 0x48c1e34f45884608941c34f17918a198c3618afb0276089478b4f43850e0a140f882589e8317542e9816915a53cfe55b85b915213cf629b892f18e93cee2d486c49e7331747774f3788822c2a79ac44107613cce548899914123c3a798c23f04053cbe2ca85c49e5b0cac4094f2b8df62b3c3be8afa9e5321ac43387c90efa1dfc2128f27888a110c5a64f258daa2102791c2ff11fa0cc2790c0ed1e3f22644644f1d82d62baa78dca3713ea26147874f19918e22c278bc34f0cc6197c63a8423071a322c05b83db01d93c564da8a251e1e2aea789c5b90a153c4605580a70d993c3e42d868b1c513c3636986d515021fa45414f0b9422006400a801712913c264cf89db141e292411483dd1df53c1e49985369e0b0d3c4204eed9dda05b2781c8cf1af13c061b582709dff079444f88de926b079429b893511bd3bf6006892c9df70d3c420838b19161b5c36c80e901c2108c57a8c751df319bc77bc4bf0bc93bd629b889512653bce36988409de3236c0f24eef8b9a197436286c910fe22cc46f81e5031a18fa776c8d5159d3bae32e88410bce18fc31e86d70db21b1405c858115a53ba63648bc10cde2d32773cee707ae0f7452a4ee7947e0f545204ee5857e1dba771c6b30d6a0062770c5970b4214a276fc5b70b622d3228ac5150a3220ca76ec10307393b6e76d8a4107c228aa76dc3d907ae289a76cc4a10cad3b5e3bd8a729dab187c5224ed383a60612768c3e100920a1a767c66115593b36049808f0d6d3b2e0e681ec9d9309a43974ec7859a2bbc3b64ec595de1daa761c09f0b3a3b063b989d9059d3afe39887249d7b16842ce84aa9d7701cc03786931a193ae602280410c193ade5418d7d14e5327e36d8c9e9d6b19845534ea99d523ace3bd8aba9d6335f453a8eaf99c229ca756c7b10e9d3aae0e981829d533a8455d4ea79a863a963bd86f89d4725c4750c6d50df13a7e3c2877b156d3a7604d86b69d3716e4024850a9d33294c55a8a79194b1b4c6524e978b4a1adc04d81d70ffe1c5c3064e958dda3a4e1b288449d232074411876a9d1f1bac4224e8d8c3e188c5174e8b8992148a744c4c50a453a1e37387249d0b0d94422820b07353a0e1ce83a306ca08da02bc0ad00ad3a0612183b29cff060c32b4e7d801e00441b94e77803e084c2a6877293ab275473b884a9cf717ec0d685f49cf304a41e34e77909a109c3308a5c9ceb04040ad4e738cc22522738c4a1098e27b2737c3670e3939b6393872f0a221cfa722c02f006617da61cc3730082010c1e54c3780ee060a5d7c031005e0e8a4f8c04500861cba4f6c76b13b21eb24f4c20d078927961148b4693c326244fc85fb13ba12b436886f893bb17ec2fc85770c8e1a0c4ec807a93ab275442549d98ed60bc43b949d58cc229fa4e8c227168527363738c3893931b9c61b4021935a00824e0c99d138126f64c889bc937726c44dd4975936a25d24b8c9a912e125be4cc896e92db26344b64967930a259a4acc9a512b1254e4c48952929b26544a64949934225224e2c44f175d02864c080a0928f26044a3494592fe251201fc02d007d00d64bb80349233008c48c49798062391202bc02d00ad014e016805280ab00b402a404d814a0132025c0a50095013e052804e809b00dc026404b806e012a027c037009d02864bc80a0803300640504017802e028200ac015014100864f480209383276401049bd939a00824ddc9ed004125d64f8802092e32794010496f93aa00824b6c9c90041259e4e0802092b327840104953938a00824a6c9d1004125264ee8020928f26f401049459376008204bc0970041025604a8020808b011401040438086008201fc03f004100d601a8020923325d4010409981320082020c0410041019e48c8066801b246400648ab923222aa046c9530119226e4a9889a926f254c49b48a992a622a2459c9671165227e4b3889e9133259c44c493592ce24d2495c967125524064b38900916f25b445b489592da2252472c96d11c9233e4b688ce918f25b446348a792da229a482c9711209250e4b88958928325c44a6493192e224c2479c97111e5238e4b888e2918b25c446248c192de2302487c96f121d23c64b788f091d325bc47448cb92de232a2ebc9470bad24164a185d6918325042eb48bf9292175a45bc9450bad0d7e482835e811b230404648b3917e0232033c8b700cd22c64588066913f22cc033400d913e003244dc89b0019226644c800c912b22540064e6b8daa2cfa48ac7b9122930e600c8c38986f006461b4ad580762b525dec0af177934860698d209b8700646e14c3d808a30f2619c889186537861b58de09baf0fac6eb4c418dd23102648c3cf19212cee0228b3a822f00e408b433181520cc2599c6e516650cce054833283cb029c0f240ed804e03b2077c02701dd0cbe054832e845b00a411641198072046212ac03b04a9094e01d825284af00ec12b42598076096226ec03d09b9137e01e84de898300ac260404d804a0132025c025009516ee05585ba809f009402740eb804e03aa722c2ef1c8937560598dd499cf220c6734c3b806630ea61ac0331869311e0208c468b9302cc2e444f5808a13d2267c033099d015e01f80568b9702cc2e545c5816617122e3c0b30b8d04160178104821300bc0844107805e041a085c02f02150d26058834880a7) (ReplayFast.packedGroup 6 0x261c4fb834f1f4e3e846198859149e1dd45718a4d0daa210463d86fb166e203443385db0bbe0e0411584070d7e068476f4fd187ba3bea7e7cfcd04d6183c3548f9c983f18ac60f4fcd84d613cc7ce4fcb897a2d147df87010daa1b4c7bf87890fa13ebe25e85e89df73bec1148fca9dd318547d781e51dd12dee1a786150716039c0708f451f022dec434886b0d421a7c7de8fb516422b3c45188db11f631d446a8f7f03ca05bc36784110b6616dc0fc804d066209fa7e5c34f16f63f1c7d98fc9806e00ec1414fc7814a02a41434fc586d60db42718c389f87210436a86d90da609643e8832d05013f062e88119026d3efe25e85e510762d127dec303061a0a027dbc30916993ed630a8fb4892b12544204efb869e27dc4c389c30c2a3edc1c58efb1076177c69886fe9f6f270c4c389f70456088c7d08fb69f63088c7c0834f160a3eec1c28fb09f77179c2f58f1b097e31d27dccb21159e31d47bf84bf0bd53ede30a8f8110ce21a4350869f08863ed65908d79159e31d47bf84b3160a22527d9c615069e08a449a8efa960b174458244b38b9e12cc2f24f03876237e478181169f63102c5d884089f5f236c46e8b211efe3eb643f86c49f5703842f44fa9897a1c027d3c68710b53e96407880d06563b7a7d1c6ed05861db27d0c98913f230cc52787b31dd629327c0c34f084a03a41c44f29800a3e047948ac08a0f1ebc768804906060a0c567823f15f61cbc25d85b309aa141a7cfc1cd090d3e7600c801500853e6e7a586ca9e533ca47cacf951541241648288409f3301241424f97826a0a127cac69f0d421a5c52883dd1ef626bc50f89eb069e08a47c584251f2a1ebc4328f2b1ede2ae455986e5108a3e5c53b83b1075e37e4087823f011a182c736896910061f427cbc757152a3d7c1b5836d147626ec02484f118120a0a7cac9af143e27ac4348adb088629dc5678b2111862bec47d892d1ebe3e3c1988a3b1da22a5470d875715653ca65508f2914a13e4e2d98f6b80921432794c3dd1afa29dc43387af1ef626bc50f89eb069e0fe47c58f29084a2ae47b58ab30dca21141b5836d1376152c4ec8773059e09b47c8c4f10e5d3e067c18f809f1f1e1c2db880c9edf08a43698d190f9e3dba795c6d50f963caa7c6c1e50d953e067c08a469f1708a46454f898eea3e1e25687009f0b08a43804f838d02216a5d8c30917613e064ce8a0d045230cc54f8cdf153a3bae42d86871c5109062ce8d16800b09040028a6714b6262c4e389fb14ba185432e85cd0d3618fc4358169088610147754f098fae1c9212bc7b315b500161208005136627bc5118a5315462ab42e683dd0c2a08a477d40058482095c002869b1e122a627bfc6730cde2bea7bdc3dd1e8b0d3c7a2400584ae3dec30a80051e130f7430a834f04523c2449ac38b0e9720ec2ef86fc800b21ac22184451e22219c1a785cd0cba3dd477788410c7a17942f386c9000a02143a5855701d224d27bdc25715322a847bd886a9efb197c57d4f7b87ba08a464583fd10b6216432d87750c7e20ec37d4f798f722b6a7bbc60d0c1613c427686b7013609c27bac65d0b9a31727b9c5810a6d3c6e2e785d115e93c5e3378f4c942316e431086c484af0d3c5238a490d3621ac22184450c2a17344e1898713ee3baa120c24104ae26344fe8a6514ba28447878a6094231a6c4fe898d19c2313453149a19eb62104430c5d51129095e120825710c23c5c34d89a114222aac7878aa69e2f08a41ee834f070e21ac6be843b088a110c1fe8f1b15563c5c7b64f7184521b4c68c8be11edf1bf4567856515f53c5e50f89eb07ba2df42ec86110c52189c51d8a9500923b44194848703ba2f0436686c9159e2c842d98f169edb0e2c06b85f91a46196c41d863e9e3708a41ee838b1eda184431486271e223ccc78d80491da2036414183290076121c0ee8bc1027635e446781189edb0e2c06b85fb095a34c43804f6b84521b4c68c87b91a461bf430885651e223da63c9806712bd3d9e24784de90c3095c52889f913123c3c526425784822184524869b1386261c4fb8e331ed20e946c28f670f962d9412b86d5069e21047ad85d5112a088c15a82029ed335f45204f678d3636143e587c91af21114435486184822184555869b135e287c4f58f2984521b541ee86fb1e52322a7b2ca1313be2d327b1c331050d21861a785d907ba218434d899f141e1b5411488410df61bf41c3838b017a1df43bf8493084a230463a486190c2189c1ee834f0daa3d861148d2290c30f741a785d910d6219c22284430f9221844ed8a0f151a1b5411488b310821bf41c580bd0962175a430c3dd069e1b5411486fb070e1dd43a183fd10c2196c320424195822ab453382410d321a7478a86d5069e294c1148a2313de26cc1ee8d230df60e1c31486270efa1dfc2128a3d152e31d40248ed116420bfc141424194ce09045604d238dfa348c1c54241869e294c1148a2313de26cc2ec83dd07160e1c78a80d7084a108c36a8f5b0df6210437e87750efa17542568861116231d444a85fb0cb6231c48f82b50c221b1436480ed0982080c2d681e104822c827afc6291ebb048c3054f5b8dc23d662e988409eaf07943674f55849209145694f538b5220d27a8c6290be93d3e32f8f4d8b661b127a5c1dd090d3d263ab8b5f179616940eb86b69e8f))))) (q (q (q (ReplayFast.packedGroup 6 0x408e34f86a10d2e28fc1f089fb138e262c427884b085210ac81188691fe240e618187cf061a297c142875700922962811c69f0d4227ec4e3898b20453f164c6861f02463f1452c50299452409452d898d2052196c81a8d7d10d6295421d903787d6404a81ac6970c523d7c52a8ee706aa40ce22083b1021e182a814ca29204a296c4fe898d109e212c214842b206635f44358a5508760fac091902906d60f1a819ca2913f6271c4c58a3f0d2e1a847af8a551dce0d542208adb2066187c52c87571616297a819cdf9205540c6214884ea05f15a42e2502d909e212c214842b205540968128a3ea04f27f400a8019002e25b2812c6710c2a213c42584b3085210ac812886910d61a848134f978c2a19c45678b21011a3f9c57d88fb12d2001c005878b0f0215842b283310fa21b3c2f58f551f2d409e3d789fb138e262c69f878f0ef6409c5318afb14c2296456787cf14be1b947f0502b89662c847e888db0ac23d5a814c12307d6121424183cb03d20c547e78270a04f3efc25e878f043e32842f2502593f6271c4c584452047110c7f8cacf0f1e2bea767c0051fe2408c7678c70a0473fc4002900f07ba3d127bbc12307960f1c1b5836d1eee30e257fc67115fd3d167f880051e8a403e80a8a489e8b3fc40028f45202a267c507900e9de33c4425986c9164206547784f45a02a3d12810c3eb1e8d3d1650789db133e3d12804c3eb2011407e54d87b9153d407629b893900ce26dc00650158cc231c27f8cff114a60f7480a501b837202fc0b750159fe2294c4f28004a00b06fc0da813a9fe33fc40029005201a291c80a901710d5406600b8952a02f3b9c1ef9011144d4056435869f0d42393c4e1898713ee3ede2138c71109a19d41a78c8b081221a41748fb697332e644c74f199e3203b2807c34f084e31c4727840b10d619d43509000a00b3fc4002900f20093d3633a8f4ca00b291c3188bb7079e0f7c2208443088a10ec5238a41144e4044213884d200a219a809c629201140163ba8a41144e270c4c4898713f227dc3d788ad200a2932808c6971ebd2ede2208a411386261c4fb8443088a10ec1a784272022188c6388e4f109a322c1c4867505d203645db889f18ea219c46c88f1115a05bc2078223057140464e18989130e27dc1fc8a2707d6404476a81231f8b30947e283c6a023109c6388e4f109a322c33a82e91fa32bec7e88acea01f0014806c3dd13c9402e2d686cca013048c1e38c2507960dac1b685f5093e010a803c1e902ad40167af81230d5a1aa41e383cb10860dac3b6831b1f393f4634f84b310fe19d477f86cc8e931d2415c4e4b804e00940018138976f110c2208445069e1a7c35e88b3159e2edc46c88d115f60b7c207816f1fa2392a801c12302b93d1663886751c9e110c222834f084e322c7a29001043a2bec45a840f159e23dc34f82b9115a219a7fcc443088a3d1457d8acf0d3e3fe2800c34f1e8a0e2444f80b91fff23640b74ffd9e8a2bea7fdc0070016175a7fcc8dd159e21fc0f286cc9fef1d3415c4ff581d20e327f9c34f1f020e24070816e9fe33eb40024fcb8f1e2baa7d6c67118e112ce34f8fac83432c842598ace800b00140d08a6714ca3f2c7c18a5a9fdf3b7c3624fed8daa29827f2ca630f72297a7eeca610f66298a06fc61516422b3c7bf8fd30bce179425f84b718ea037c6444fcb9fda3f2c5324fd7897a14227e5c86913fa26347e587cb1dd629827e5c86b0d423f927e1c86b0d421a5c43485910f5e18544fd89c713163ef4567808d1fae25a47e58a59197628a47e18355075e092c11f8fdb14bd3f0e7de86a10b2218547e08fdd0bce19cc7e14cbb8c56182c0878123197629527ebc74b16422b3c0468907112623bc1ae80b70172037c1d88fd708153fb6532844508863f927f5c21f1fd3089c7f3c61516422b3c7bf8fe71fa6179a7f3c0e501b612ce63a84b319113f964fe898d13f6271c318885918663bac3ba8a6314c21b543d98c7b19321d3c67084b70b1214d47f1c931159d3f863988bca9f872b3c0468fb9112623bc4b4835d1f853f7e2218441088a18544fd89c713161a5c34f8865159e230c4968fdd0bce17a444986bd097a0d7409b8a591c36043c7168a5e9fbb35e44678acf11aa20ec41f85d10df6046409b81e31f7205bc16f840e9fb713ac39748939fb2210437e835b11253f6636c86d719113f5e7eb84389f83185434f8b21159e02346bc890711de233c7eb84391efe065c0cd8fc10bcd3f5e17182eb05021bec5a18f318db20962794c1c1076107f611f8123079506860028f290342294456081fd1e6228ea7eacf7f18ba3f4e2e785d119113f4605f81189e630f6c4d78a1f13d63eca77dc20d059d07f652883dd14a218c40fe4b91876221ac13fc10f172107f61148c8b135e287c30a8f4513d604bc1148b7b088611147c08ee90d3e2b3c7bf8b2118ea228c7da844114ee0fac21d834f1df6210424181fd065209fc2f284b900993bee41d8f451f0204bc4d78a1f13d60d3c5bd843b088a110422183fb1dd229dc34f83eb02463ed479883ca83433ca400281a114a6288c4f789b307ba3eca203c36b06da25d20d0cefb1fa23b9c0d0840710d53e860918c1e880f0f7c51386150d2e048c307860b09aa18ac52284bd0a061aec2f285eb10760e0c5a241a1888611144fc89891386) (ReplayFast.packedGroup 6 0x261c4e18a471112293c3df8acf11aa3dfc83083df1fe5418643387b9149635f4520886b131227e421d83f9144e0fac8294ff388460d3c6458ff305b6103a774c86b088611144338ee907b6416c550899b1416275c7bd8889153e1efc6478acf20bf2bec2b385631f093ba6435843b10ce35f41fc8ee9154228344ce8a3114da22241f58a9f0f72414c54d4deb884a37aa7f7c1e51dbe1b32774c67310d6110c222843b10ce35f41fc83dd0c2a3dec5be8f111dd225dc4dc89eb139626fc44483eb13ce414c3dc89de9eaf196c1a786970d421a7c7ab89f7130e270c523865302c63fbc51383df01ce0e242118f7f2086417a7f7c9c3130e27dc34f86a11fde417e43490578822102c16e83091efe2b3a7f7c44120ae29027abc6bb0d3e1a8434b865b069e3d5c1ed905b1542266c50589d71ef6194c0b18c8f11122a7c7d8886908221ecc3e08acf11e62bec15c8563043a080437e4fb190ca410c406856715f53d5e34f86a10d2e196c1a783f91eae2a84506899d1416275c51883dd1ef6193c32981631c8e222454f8fb114da110456d8bbb1bf210443d98243159e23cc15c4fb18246182c307862b094a166c02b8fef09e93d5e35c86bb0d2e18c41a78f571f6202944ff89f307ba11041d88bbb021e092c5098c1f209e183a7d8c69f069e0f747bd8b7d1efe3ec422089cb20853d5e35c86bb0d2e3d5c05289f30246182c307862b209f1354824c50b140d3fbe09183eb02ae11e48294f578d721a7c34b865b0c620f747bd8b7d1efe3d5c5bd803d137e048c305862b20913d5e21d904312ee26fc1f581230c9e0f1c307836b06da1294022440d800a10347ab8d7d148229b44ff86151fde413a7abc34f0d421a7c7ab89f7130e270c5238a410c2a3b9c2208adb160a3c0c5dd8df901ce3174567838b03e23f4a7abc69f0d4218c41a78f5707b6416c5508a0b13ae29b47bd844115b6323c1d88bbb1bf222240888243159e2a7c46a88f30f6605bc15c84109eaf1a7c350834f1eae282c4eb8a6d07ba41462208adb1e060ec405b8da69eaf3d5c05580a70c2a1b3a7abc631069e18548128f571f632dec01c803b076e272a7abc3dd16fa1a7c3508441088629dc4e5888916423fe453a88db0b6e3d5a206c34f000a10347d8886b088a110c7f78a5113ee261c4e18a4707be18540738889149e3e041c486c508463b7a7f7c86b088611141ed90511542266c50589d70c463dec4448a9f191e3fba828c86b08861114828505d843a0e2a828c617209a12cc8284fb18c620d3c350869f20ba29444fb89871386291c1ef861501ce17ac7c083890716108c4448a4f10223ec443448118d3e1a84221886520862c8476f8afb11f615941978810a0bb1a7c3508631069e0f6c82d8aa11336282c4eb86231ef6222454f8c8f20ba21a43d987c1159e3b7c46a88f30d9e369c1ed834f01b204d40b7840b08220e1415c81f9050541764eb8a0b0d3e1a84221886516424172647c34f084a323a82eca0b13363e3c63a505b81ce0f6c1a78da6a0a3039c30b83db069e3dec5be838b043a3f9c01c803702711036002840d14a227dc4fc89891386291c30a905b10d6219c22284430f5e22245278ce10f7e1ee45268b211496236c3729050a0b7289c4e189f70d2e1a8434f81230c16183c31584d5148a415c43490591112293a82cc6150b721f0459088a30096142a82bc6970246183c26a898913f20fe421d886507d6414c1e5850514951036002840d10ce41545508a3111122a7c69b87b915163e8454d50558c2a3c44827505382460f1c1e58de106da09b461c8fcf09e22e1a828c34f0d9207940c58425031a2b8c20782af0ed9413e4358443088a0f747bd902516fa3ba436486c513d6079444488dd13ce16dc57d440d869e001434b840d154228c41ee81230c161844315805715160fac4448a9f0b721b3c0ee81572097035c6d3440d800a1854206904d2095103630a840d209b02ac05386cea09718c482589bf16f5412e34b86310246182c307862b09aa41265bd803713d6274c4448f1313cd2dee1ee822916f51036206902587ba3e02767c889135910367bd840c93ab3b7c7ab440d8c2a103401580270bd51036221869f0d4210341f589bf111e2c8476f88db1ead1036432843b0d2e0fe4206803d12ee00ec4df8123078e183c1b5836d187213c438889de881b110c21d869f0d421a5c8218b2115f6236c0f286cf1dbe16cc206888f9476222451c440d82460f1c305860f0c56223c54a899918662a4a002c0051d9e299c206902514b6297434d886b0886111421d8d7d14aa19844fd89c713160fe44ea884f05d610ac8248623204541264fd89c7131628a481583eb1f89411e214884d05be1022822c7c11e59410e2228443159d40fe43f858f0a1540e63c889d09e6b0d5479a502988ae409a206cecf000a299c8128a5b13f6271c4c590290c4610346be886b1bba295422284432046196c33a903f14ce219c435843b0afe2f045f087c90f7e077452f8a6114c62634243833f204e1ab4095864f0ca637842a5817d0129408e4358443088a213c42586c5096610a42b08b4c881b28fc31889fb138e262c34b86a10d3e408c33a8677208221a481c8acf11aa2bec214884d05be1024206835d02dd40e61f09038a08327ec4e3898b088640fe5678afb207b10a481dc7911099)) (q (ReplayFast.packedGroup 6 0x2df46478f11176241547ca8fef20c6410c57d865f0d8a155431e864107fa3d0410e8c8aa0c7219c2bf8be10d6e075c830902516be22245585061809240fa7cacd7d10d640cc3118f1107ba323c5be8f7b0886111443386ad0d523e54828c7af17c21f244448a1d156e2ac4372884506da0dac01084f100323fce136872e97630f743118c8f16fa3dec433886b0f7e2ec47abc03700763ba6114828293ab0c24435840d000a27547ab8ee91afa0f747f98b7d1ef6418446590510c3e3a347af8a6aa0c327cc7af89fea0a32df443387b91afa232c308875714e23d7451a504b9dbe2bec0f2865f0d953fce7f989be9eaf0f74435844310ce00143118f7b16fa323c7888f571fde41448128049207e3d3c82550518c463c441ee8c8f1ef61d5c4449050a0bf099c1e2505187ba2df44358443088a279c7b88ab09fdf22245544f5787ba188c6478b7d1ef6219c43587bf0f722ec482d875713bd2ec67888443088a3b7c821905f0d8927561ee886710d60fe434086531eae04bc3118f7b16fa323c4ea8ef10bfa2ec43df8fef0c4e416a7f7c4ad1e22110c2228edf20861b1457d85671f092ec682a8d7d10d640cc3118f1107ba323c5be8f7b1762219a7cac08d12d208a47b78f2b0fa13bc60d280cb02092ec63118627204a01245d8903f1e4d232e43387bf10d6110c22288ca9bd721ac2218445069e10946f58ef107113d5e1ee886b0886111443383f91dd21efc5be8f7b13aa18443148f11137e232e7ab88b31bd6237c7f7474d8c4e182a184c40d0bb23e543a683df191e2df434f86a10d361a5c206834f000a0fe446589f71386292434089d50ca6189c0b18a4520a221a4208840b05ba0c24567808d10be2bec4818775111216cc1978815149d41464e189f70d3e1a842218865011a240c4448a4f120b16e4406881305ca0cba465c74d07be188c6478b7d0d3e1a8434d8697081a00147bd88cb10d224144ed8a0f11122aa43dc87c11dbe2a946bc875716ae2a347b3c0490a163d9c286490587be323c5be86230d2e0d3c1fc868113aa194c0b184110816241405380a5027a0e147e349058d2e1a0432983090c461a7c350869b0bb2189c82887b320b62b3c47982b9000e002c1008904a0a3409482890559112279a828c0490c460f7c34f86a10d2e2b3c6bc808d11122bec5ab89030b662ec4198850b0a1a29d4142848f0496137a465cf7b07be323c5be869f0d421a6c2ec800508822194465905113b6410c4448afb1f1e2aa2828c3df191e2df434b83f920a22752465c62307be029c02e80a5209a04f409d867d01b2252c4658118a0a3188c313905120aa416e01e80371e26274a82ac68110ca1a846578fa4a0a31a5c34086530886110434f9025009240cc5d8904b95f623f4821833100760a12819c88914e940964448a929763188c09780490b66142c28684d5095a183c2fe8129034a04123a6c697081a1d3430f8bb114a228ec54a83dd1ebe1d5c53b8ab308823ce61258bba9763187c308869b0d2e0fe45d889d514912ec61ee8697069e0fe44ea8a33151a3d7c3ab8a6f1e6e2a924eac6811a1a17d42fc86530c9e06940658183094215ac04e808f0a9e2b8c42f474d8d3e1a8434b840d069e00144ea89eb143e29444458a3b07ba200c7af8a7708822b6c6fc8f0307620ebc04680c1017e092c4b4884108221d343e849d593aa196c34d834f000a2ec45248a330c520f747d84bb18cb60d3c79c83dd176227cc3148fb1a09617e279cc6970ca6193c68683f913f2289c31485f50bf212842b580ff01ea060c42f809d15c6153a5d8c697069e0f7481283dd1bd62df47bd86970cb6194c0b186bb0d3e1a842ec834f1f6221a42088309159e35e446288f315f62d5c2b1888917621ecc15c8007043a03b41c54bb197623ce45dd8f030a06092c00484de9f631a5c7d88ee9888222245d84deb869e37aa4eac69f0d421a6c34b834f000a41344ea89db149228cc7af83dd20a229ba4eac697069e27545288a3b07ba3d7c314903314ed275682686970d02194c32781631a1a1a7c3508697069e3ba44fc89871386405c5138f5f0c5229042fc85f515b637e46f180ff0ad622cc212842300f6237c42f87a113aa293a774c697069e0f747749025807200ec4df83b31fe73d7c4e54ee987ba2df47bd869f0d421a5c1a78ee910d2102c208842506122b3c4598afb11be07944ea86cf0b66222479c4f7d84523caa79ccbb115262eec3ab824b15613ba634f86a10d2e11042218865208622cc46f88f30a5a0d3c4448bb113aa10946458389081e087406e82b919121b84657874e9763223c7af8a7496f70d3c1c4840b081203840de8bb0881b00142068b7b10d611142218ee913ee270c5248a470b9a197430a8f389dd321ac221844510ce3ba41ed905b1542266c50589d71532188c4448f7b153e1efc647904315f63b7c32f86c49dd321ac4338ee91542266c50589d71532222454f87bf20863dec7f986631ef93fce6be8a6d10ce1ee454d8a311a6e3e845454f5790d6110c22288670f7e22cc46f834f1fde3bc421283889dd321ac82a865d0ce619bc4cf89db141e0f7430a8ff896f71a6c350869f133e276c5078a4915562a6430a905b1ef640945bd8443208622cc7bf88df111207945548edf0d9d10360028631081a3d5c4358867088a110c7748a5113ee) (q (ReplayFast.packedGroup 6 0x3f0e34d869f0d4227ec4e3898b10ca1f043d987b914c2297c3728feb1f853ff636f82450e153cc651f861513f6271c4c58d7d10d6219c22284430f721efc5678d7916ca3cc47f38f7f043e1b6436288050df53cc61968789044e0a0479886fa87fb0cac51f800507fa187c7fe8ee707c22224514906d14c53ff61958a3f07fa187c27b8a6713f6271c00283f91112298c39f85b920c628a47fe8d3709664192831c5b914ce04bc0248f6b0a1612b426a906f0d2e1a6c831506f90ce33843d787b914c22e3452f49dd8bea223e250840d8ad613321fec32b000a29644448a6314ce0fe41fe8a29081a1a5c34d8a5d0eae277452f8f7914a910365148a6713fa26341fc8d7d10d6219c52a843b0f720fac4478a5e87fb0cac0028a3f14b2222453185d913f6271c4c58a67025e188c1fe906f0d2e1a6c52e8681081941be259886b10ce1b1436490430b6e20140f1891d20de2bea1fec32b14b2299c32d83fd0d2e1a6c52e840d8ca6189c778902487fb0cac0028a3f1112298c2ec8a6713f6271c4fe898b131a0fe46be886b10ce338452a844508861ebc3dc87bf14c22b3c52f891d07fa103452e86630cbe2bec3c4906f844e37a2836c5b91ffa404469b4ffd865628a44e38a671ffa3eca832c6cf0d2e1a6c3508a5d13ba1a043298a5502c60d5456d8df91bc6065c7f7506394ba1a04828c653206b3bc42fe4ffd865640d45334fb390d6219c366844508861efc0cc8ffc86570c24529900d06553e2e2e6863c9edb229c458432b8612294c51189ef13660f741958fb315453c8636281b70d9d232e2db856510190cae1848ac1000a22241848ac114a60f7451189ef069e2afc790869704523e2c46584250cb61a0455690630d321a7454b861f0b721b3c8328fef06563ef44094f218612294c1ee8abf158217644f789b3069e41b451e82291f160e2c21280d720a22ab4465865b1a6e2a5c3168f6d1a4605ac36b86d91e4141b61848a5307ba2afc7bd8ac113de26cc1a78623191e08a41c588cb0cb61b2436281e1026a4024195828691970f741a782290716035c465506b871241a606b85fca0cf189c2fa50658d2e0c2452983dd157e288c4f789b3069e188c114838b01ae4144556869920c62a5c2dc8ed11ed60cac25d8f77159d418e31387571a4641563698ab4a0a31a04465ccb31195412e31485f89edb08a41c580d7204a3db455650258d0217e23a4c1bf018d08061008748a02f035c0ae500f865a1e34407500981563b7a7fecf111fde1b327fcc42718e2393c42686750f2231d27dbc92709b93e367e98840895f12bc26f4f7d8ed621543274f7787b6323c7fe4f7183c22d326f5c5950b8d2ede2cd854e93ab2754327430986122edc1ee8deb1f5a291a6f5cbb706120f7480b83df1dce0f3c638886b0876289c4c4865b20252ede1848deb201e3eb452389c3130e27dc3188bb710d62ed43508e4f1f6d37ae4f28308976316c429b4b7d8da21c2a4f0c36d10891556331855493bb1a0431485f901ea03fc2fa8d0d1ebe1aa4091860d093e37ac022440d8d02193c206875910bd26c61b586ed1089232e6578f84911f414c7bb455582ce18fa283c63f0ab21912206c6e50d022114327836d06d6152c4f843fd8dca22241fe884506da0dac46589f087fb1b94340884506da0dac4f8854b0ee6276432b82cf1de209b473689dc86130c246be840d000a15544458a7707fa28ec1f58f5f147635f453b89b110d610ec1fc8f77147635f453b8a211362219c3d7886b08760fe4091901320a60f1c34186471566210c76287c315710ff62aa8a51061210345be8aab07ba323c7bd89af143e27ac4358443088a27841ee8c8f1ef626bc50f89eb10ce21ac222888f07ba188c6478f7b135e287c4f5886710d611141a786e504523e2c1fe8f6d0c4e2a54024903f0a0d2df62aa8a5107ba323c7bd83091afa29dc002888b135e287c4f5886710d6110c22289e1135e26c450f89eb0f5e2df4447c88f15712df6372884506da0dac4f8854b09e23a4474349e19ee22aca447c7c91ef91556184886710d610ec6be840d000a0fe42aa8a411112293c3dc8a4b111e289c1f589891eee26244fc905293ab074c32b488f800a22245278ce1149a219c3dc8a4b1afa29043d783f9025e223c6708a4d10ce1ee452586e51afa29043d7884506da0dac4a984f10c1e0f04397488f8dca2224447884506da0dac4a988cb9d8613c435b872503ae2d3c39f488f8dca1a04422836d06d6254c2a5876b0cae1dcc4ec87751de20b3c4f0826d1cd91556206830910d610ec4338d7d000a0fe41ee89d50aaa223c3df8b7d1ef62ec481288cb0c22372482884251f1a27cc7fc89fe9f1b110c222843b208622cc46f904b1f1a29bc519865b201141461ee8f8a9f1b3b7c7c6502592ee26fc4e583eb1eef18a47bb4bb187ba3dec5be886b087635f41a786811a1a2ec446586111f61232e78888ca976326fc81b89ca911f0014206830913aa1554435843b1afa0fe44479033176218a46e48ff987d63dda7f7c1e51166237a5d8cd7d20660fe43408d0d1762184430f85f50bf2409426280ff01ea1aa475c8deb9d560dac32b88450dda345a5d8c86b20aa0f7422184451afa2df46f58f111ff22ec445988df03ca3e56366855f0d912ec681988670afe1ab4828455587ba21ac22186231ef6) (ReplayFast.packedGroup 6 0x2d1287ac6d70db22bd2879c5d10b9e2ba2878c87921df1ad4359845d0141400e017802d200543ae8758020a1db1b5c36c8aeaa1d742f44ac50e98f2a1daa6f5c033005a01cc2938deb0a55439e3c28020a1cb12fc25b8aeaa1c71fac76050e18b3a195a86fc02f005a07a408f8156a1bb00bc01683cb02ae0c8c0f480a0a1b70d8c4a650d98456330a86bc07700ea1eaa86ac1790cad434e0d3841ea1a30bc420f50cf860a07e415b50cd95ba107c18e8b00a1971b4484e86f8a1931bec863c83d070d431623284189e7b155c260449d908218fc321849d0e8e1a8c2ad8f3c95d3088c5744f098dca3c2281dc42d2075430636c8351108142f636987b9217a1c2285fc03d218142f63dc88670b1a42fc01e8869217a070c369878520e2230c49686f90b1a430e24784dca1832bec85750bf8f721b4c3c2880d09f21be285ec30b1bcd42ee61e8606a173109c1c450b787e22ffa85ac6b30fe62202859c1cf025942c637386e912e142be2c690ad83862b3a855c3b106160eca854c0d906a60e22853c0510a4d2bde36d8af69d83210c76050a58992419a851c01700320102850c6a317c1427e3eb8726a13b12b42fa509b815602942868a06a1331a8c43350978452330a84acf272086158c7e985e8a127173431f509181920412847c6251ed542361a28834a1170964844c3310501421e0f982db057142160738138a1071e1440a508188121d14434507f8cd619b4793507d9afa29d283dc50f093e1332449c111112541e61148cdea0ef219c67087b9155d41d62118388a0e7035c2f45071815602a4409506f888641b63e08868a0cb08a47e34cbf8db632fa831c28720bf0a0c17f8330a0af019c49f416b8c8a18f40b581670cca2baa7fac34f084a3fd2829c4bf0f0e3e12820c6650bc940de0738da6a063039c2f4502d865212027b3c6211ecd40a62828fc118ea3f1633a878b10953f0633b8fb38856213a7b8c36b20bd36ce2dc862114223d3436686771ee132ee1968814939b37747a68c748a0b10a40fec78d109900161fe88470656299c4fd89c7131628fc002888b100607f428286970d421a7c4e68a590c3e21a465d8a551dce0d541d88bbb1bf2043c1218acf0c16183c26a8db314523df43148a5a9b67012408885090962322265dc61f0d36297434f86a10d2e27ec4e3898b19761f3c59088fb1f6636cc5148f5f14b619c48164db38c3e0f840248ed1050a1c1c284850b0d761bdc4254cbb874a27ec4e383f914be32ec7e08a2899770f840248cbb06060c341424cbb964235e447d8b651f663d0a4e6c9fb138e262c51f8869139a29547738355177637e465d90470496090c5148a5f1fce1d5c52d49cd8f5e27ec4e3898b147e273452f87c30f9e29846d98a5b0ce2213c425842908563f1430a902a9f8b0f847cb4db38c4e181c30584e309ce04a4095896d204e099c19f845705920c9a282c86b03fb200c4fd89c7131628fc2228441088629540fe86970d361a7c4328a5d164235e447d8b650a0a28a41f086231b6629640248fb31e860a1436980490e12135426b860f1eaa043c1ae8139017a21027d9c33105ca3bbe214884c9b6728fc4fd89c71316273452f8ffd1b66296c33890311fcd36ce3138db30c0d27364fe873109d62734668860f025225b20fec44114aa10ec4fd89c71316263451f81fd0c3e3774811865b0ce2296c777903714513bbe30f8ddd1e9a219c2229061208107f651f8867088229542218445087627ec4e3898b07f207f41e783e114523bbc6ee90230cea40f47e84eef8c2a3f1452d41fd94b2110452a8443088a10ec40189fb138e3bbc51483eb1f661f3459088a311f601340fe8feb850a0a0c170833083fb28a40fe8a549f6728a452c844114aa110c222880313f6271c4c58a5f1fd62c846bc88a311f62d940268f43066201840328fb29fd71cc43d789fd131a15fc3e48a610dca1c9c75f826b04da13944f88f9d06da375a777c9fb138e262c3118ddd204619d477787cd207a3c9a777c98b13f6271c3118ddd204619d44018a5f0e623bbc7d9c443088a230c793896b08521f44798c78310993bbe3d787c91c2229821fec32b14ca299c00283fd1e623bba7bec6151fd53cc652d8a3f13f6271c4c583f91112298c79886970d361a8434f8a5d1f6628a428288691efa1ee47738a5f1f83048c7e084f30c1d3df64448a630f6629843d78a290c2a27ec4e3898b07f22ddc52f86e51efa15247e08a551fd70d541d88f030ba202dc05f90570bcd3f064fe898d07d6414c22c90288a0b1a5c4fe898d07f210ec220886514aa0fac09190530c1e0f2c52f84d50a093ece2dc84f714b6185409780490c5e360c2854f318b72185478b8d0310d6219c3398fb30f7e3c9c1968ed105d22052777c32b14ca0ff452d8615147e299c0028a591e620f3c77383e1111228a45318fdf145227ec4e389fd131a0fe44358867087611142218eee9e630cac52c8a6507fa296c30a8a67000a3cc45148cbb088229544448a631f823f7e34b8fc38c563d727e0ca29088229541f58443088a10ec4fd89c713fa26341fc88671ddf3bbc3dc8a5d20a6297a65dc86b0d2e32ea798c32b14ca0ff452d8a67000a299451f888914c63cc47e18adb1f1e21a47e0832d0f12203a7e0c69f13f6271c82184430d361a844c58fe715f6087c0728fc11fbd)))) (q (q (ReplayFast.packedGroup 6 0x1e3c2598db70d4244744ca84271f82263457d8f27159e0d845d7886913220f3c6fc511d9dfa26d47dd851d1096213c175878f1b6e1a8425980130022003c1a5897f12ee008c1b1836912da26441ea8e4f22372bec88ccacf222f111c6fc88689b6f12cc433886b12fe25dc0118865061e37746db86c8a21f25fc00980110046003c3d787d710d2219c4ac8447217e2f52885c549014143f62fd89c0a1ef0b2c3b64fbb80260044007865b0ce234344e04efd910e11c26c5c6810bf926864d0853488e311c487e89b491db117c6c5481ba1e221da2efc6b3014111c628e881b079e200c0098011001e0d2c4bf8977004611c4686899d1dfa26ec2ef898907de0fd44b689672076039c476838b2216088c33c8fba8bbf0f3c1a5910f0e82177c4209115222e43dc42651178cf619e436c86d7079e0d2c4bf8977004621243c886f30de231d41c385e915ea263406d83f11309445673e884a8bbf0d2c4bf89770046445c425884f0f221e3c88a86f70bbe0e2c4c6836306c226544c8842b08823eec1218bbaa22b20ec4bf8977004617ac37e819b2229445e41d897f12ee008c33c867b0bb61be437e8791222b087c650510f8026004400789a90ef61b544258ea30bb62102885c3cf12fe25dc00980110046003c1f783f512da259c81d80e718ea0e2c1118f1b108243ee37a85e8a1ef067c33c834b12fe008c7ea898d06c60d844ca8991085235f42208adb15f616445dd8df912c6092c3e84fd59f0a08a47e5c5e307153bf642d847188e21476019802f0c2217ec30a899c88e301bc03984710a3a1a5275dc7d71fc139f642086f10bc9397e1c58e1b8dee17aa28ec81b08e2267442c865b0eea1e541e780130022003c259834b13521b5442085cf0ba23154401897f12ee00b401180311d461bec64c85df0a3a386c4c483ef07d20fd41a382a712da26444b3823f21b2088c5f18fd5075e111c5674e1b92fe25dc00980110046003c889821f044e26347dd8c8907e224f44b38dbd8b7633260f186ce8a3b004c007801112de25dc01187310e6e25644a987c31c363ff477e44718cb6004c008800f069625fc4bb802308e214744dd8681221225244358867061e21643ba879513521b543e488411eb6175436481dd036a121c56783471912254c10f86fa8a3b196c0098011001e211c425884f0eea0bac3bd878f12e233246de88670d2e37240098011001e206c1e7897f004614743eb87db12b2189c31486d30e1613d44b387090616183c85f810f032e066c09b4dbd8cb625fc4bb802310ca0c3c36484b31bba36de0da8b4c999321a43d7851d90861db43b58dc91036004c008800f00e201cc75d85490c4e18a44cc85c512ce20d44178329053e0cfc4a982cf1da20d8c114896c88e3372432d80130022003c40d884300e610ec238886b10d244243d789bb10961dd441a88310a3a1dec75d85c51cbe25c240dc0130022003c421897f006600bc0118baf12da206c4e08dc90bfa196c66489b51b7a26ec425884f18e21dd4175842f129a0da44c8877b0f1e0f544b88afb1cfa10ec2098db710d139f632d861112fe25dc0098011001e120c194834712a608a42598be30502091c5674dbd8022004c007881b138233244da8033005e17f432d8dc90c22442443586c9087607742424cc9975e43ec885910f12431f94359887690372ebc6de89b51992374443c887b0fce1f9440d89210141374622a845b1cf933266de89b5199237446de89b50022003c0098baf12da26ec7e583dd07aa26244de834708b6120a7e5c0130022003c1a5897f12ee00b40118031070e0e241148223045603840748989068e441439b8733054626644ac823f097a1b4c38786f909ae3f2a6e8cdbd136a00440078013175e25b442c89bb084e253422a8dd110f221ec24287e5039a02826dec0130022003c5d7896d108601c4016803121ee0f741ea8989137a0d1c88287370e660da4151899912b208fc13084bd0da6327c38582cf0df236f44b850f78022003c009884300e200b401890f7222a0d1c39b8733054626644ac823f097a1b4c64f870b0df225c43d787750eda0c6c167836904e94456008800f00262ebc4b690f712a64454241848b039610ec431834b10863d144a6836908a2264413780a1075e092c4d287e11cc544560098011001e0d2c4bf897700460ca4412822907160a1c07380e101d21d2c42c89bb2076210486086d71fb22bd44528c75009a19e430c8fbea1ef00440078013175e25b41a5910512a608a41c580e7130a4454194833f050208fc0098011001e254c43185d912da210c038806f00e63d144a683691322092c4d290f70e4e1ebc3eb85a31036361416880a10a9e21644a491110d2a193a88ac0130022003c882895310c62ebc4b6834b1086120c245843b03d23d144a6836908a22644050826f075e092c4d287e10e4d441601680312209444e11486faa22307640e9841ca21f02846e8846b1cf944360ea8156a21711a42368e7ca21300cc01780130022003c883c5fd0d021a6c4a45105868e0ab2881c6971af943f687e86b30d6a0284880c7e721ff117443c50fd80260044007887b10ee1ebc3ef87e70fca1f644ac80a11352075436d8bc50c1d43ee43c887b0fce1f9435a80a0a1f33c6c470822ca1ef210c392872b0fc609ba876c22912fe25dc011905321da) (ReplayFast.packedGroup 6 0x450c3dc89a509d636267898998987b221461e4cd790360d2c0098011001e44a489283b1021e182c3088471004243f44c2862b13322f742dc8cd71b112f763df8bdca1fb04bc40d834b002600440079129224a0ec4087860b0c22183c77e84710042450c3dc89a509d6266431785b922121b326c4c81b0696004c008800f225244941d8810f0c163624238802112fe25dc4c281171e0618ac4688999116616e486dcd69102535be4c2897f12ee00bc01681dd1fde055c12383f5131106360098011001e44a440d834b224a0ec41d7818d032e067c0cd90db21fa043c23880210c1618ac3088d6ea1fb004c008800f133a043c894896721fa04f42f3860f0c16447c317897700260044011800f09ee13ac02789591146093c78d511f80260044007824b00922694275896e831b0044009800f069644a489283b1021e0ebc40d818d21b6267488f8389131a2ebc1f783f112a6259c12589a50c1e43f409e84eb0092266288fc0e901ca447a86dc0130022003c2388021006600bc6e485fd0c22196c36785b9224506368949125032a06340098011001e0d2c1c4898d0816436a8a1d12510d14506315860aa27f3dfc89dc0e90bcd449689289b51dfa206c21d8c2e9a2b25fc4bb8d14a24b004c008800f1dfa11c40108447088211244a6836312da44ec32d913f138237248849124a27f004c008800f225211c4010897f12ee44fc3df8d15959e2c840098011001e36242388021069625fc4bb80231a2a3f643c48787108231d47e980e904460e2a89fd13b0cb6004c008800f225211c4010834b12fe25dc011851d09663e3c5678b211a2a1e2472f80e918e944ee77e80130022003c238802112fe25dc686885f133a1dd468a8acf226f1efc89ac69f10cd34566c4834b12ee008c89f481b802600440078efd08e200844218697103626d46708971226e44ec42a91351a2944ee77e80110026003c34b84710042206c4da8d89069625fc4bb80231a1a267442f87752276111c2208449129a0d8c4b688670f7e2b3c89fcfd910821bec89ec2231fa544ee34b881b10d626d289bc697103626d443580130022003c2388021103626d489b87751b120d2c4bf89770046111c2208449129a0d8c4b6913b0f7e2b3c6bc8fd910821bec37c84930446225289dc81b173a26d289cc3f51d9544de42c8efc9037004c008800f08e2008440d87750eee44dc4b85135802601cc89a51379dfa210c009807310b2217c437876b226b1674323854c903744d489b8875103544de89a80130022003c34b8efd08e2008443c87af101e0ca428e848710b6077471d5135910a3bf60098011001e3bf44dd51338f5e0c9a898c26322570cec1934efda2563eec4254d89802600440078d89137a0d841b4896d132a3bf484ac9bb20eb3eec6384efd802600440078d89137a3bf48988d769dfb003c00980111b1226f428e8efd08e200841b0896d06d22654003834b12fe25dc01189b5061244cc4ac8b770f72219c34f9109133a03845828f8120ea4252899c00f002600446c489bd07d211c40108369108601c4016803104ca0aa4151873506520cec4cc82cf0b72205440987750eee1ebc3b68970a263003c00980111b1226f4238802106c225b41b4899510861a5c89889b50612219c43583e90f5e1ee421d89a504ca1cbc30283caa263003c00980111b1226f41b0834b110a374435a86b30d5621e405089490fea1fc42ea895916aa26a2897c7f5014144b6213884ca1fb004c008800f006600bc308861d21f931de63b89489dfb003c00980111b1226f41e7836112da0f7c4c2802f005a3bf409181569dfb3bf430883cf0022004c0078d89137a0d844b683df130a437c1ee898908e20084019802f03ba052489080a1225a27042fe862d0cb635be6b78998a25b3bf4308898100de01c4039800f002600446c489bd06d20f3c1b0896d07be261486f8ac3160a196c32e894921c34384329512184c2115c1e54efd801e004c0088d89137a0f3c1b0896d07be400c4c24d89a252004c008800f1b1204444c28efd138218a46e44efd9b1202dc0608efd00260044007851d2262179a77ec0130022003c6c48111130a02dc060810f1dfa26d428e85e70bd219744a486ab0c1618ac25e89989b13004c008800f069644b41d88d8912de44844e086271b914486896851d0ba244bc89085e6a25f004c008800f226136260098011001e11c401085b9225e26742e884bd1b1244c632d867110b626ea897c43b00260044007847100421474019802f0bfa196c362869710f626d48848d3f137544b6898899d002600440078efd136a44b4338912ea25b004c008800f1dfa44b44da5131802600440078efd136a00cc01785fd0cb644b6896912f910a26ea896c84b2257004c008800f08e2439a77ecefd22530f3c1ea9127975e263277ec86308e2222c0098011001e0084019802f1dfa27046e485fd2212196c892cd372247189c4b74efd8a3a004c008800f0ba244842f485e70cba3bf44a4512181c2036c88fc98d130a0fc45d74efd88e201cc03888631116196c42f87a70ba2004c008800f069612f42f1896f1dfa031c1d881630876110432b894d223b1d8420e4efd805e00b40878111130a18ac0ac847d02b911c60098011001e11c477e888913753bf628e8fbb1dfa26d41a5897f12ee008c427884b05d6)) (q (ReplayFast.packedGroup 6 0x24ec21b8063032e1b3c09e84ff0b753d2e0098011001e41d442d89490cb6188c34d886b0d9210ec7a54f7d801e004400989bb07f23df47c689c0a0eb00cc0178d8aa0b31a6c435863f0876058c20d4f8d806600bc0098011001e34342fd865b0d02252434d8a1122453df631183d5069a25fc01180e718b20e2c1738be91efa19cc33785ca9efb2f8c17384b30622228c4838e4503c610da722c6cf027a16e4027431192fe25dc0118f1b164207c40f984471ad237e41884be981ce18744bf802318ba17a40cf85630b9710dc44f890a8293004c008800f07ea3914010847113220f541a6818d00e201bc017802d006205240ab815d03ba07a430885cb065211d419d841b08320b4405081850a922fa41548f7d0c561ce27bec7350dca1fac4cc876b0b7237ca5f4c329006600b40098011001e0a4c13a86e50fd61dac3ba88150b5216e44b784e90a49172e0098011001e3914010847113220634038806f005a01cc01882a3055a08fc1d7843b083610640c2831b05a2028413a85490e6a1fac38d89990b962fa42d34e4588e200b40088031068e441460e82a30e66114413a4c1d911230720a4c3f508e226441ea834d031a01c40378033005a004c008800f0062043c1d883b3087608fc20d841905520a8c0e78313068e061416880a100421aa42a4864f0cb61a044ce86151c8a07740a486cf0b5216e44b784e70a4539160c6802f005a058431588450dca1ce2238c991037226542388e45130a26d40098011001e2b0c4b683d51efa3e32800c3f522093df6220897f12ee008c5958869176a3df27c6c011001e004c561896d07aa26d42208355005e00b44e0830907ea0ec4087862902b939160098011001e26ec7c68e4513813e3656180130022003c4b689b501ce0f64220835512fe25dc011838b1afa21a45da83b1075e07c40e08df902222b3c7ec8f8c9c8b26d4019802f0026004400791071af9178630880130022003c32d85e11c8a2702238c995002600440078ac320ea25b20dcc1b921de11c277ec58b1da7124429a4471801e00440098471137606e40c6806f158625b483a894d1dfa3b4c20d4efd8d5606e2238c4710372221487841b988e2264443b8011001e004c561896d225222040098011001e22144dd834d12fe00b40118031087611542398477075e0ec44ca823f084e31c47e082a3081619d4330895303724002238c4711df93c4e1aa83b29dfb2b0c4c64cd78ce234fa4c0c89f121610c2238c0130022003c238845f013a1ad443d8885110e26ec01089810fd2335c6e8ce731a7d335e0c680130022003c6e88c71129a05fc66b86589ba302740098011001e196c33886531382073c7228d6f8c1e189c27a4981802601cc4c04cd78ece10824c0c9a90a9e2602238c4710fea004c3f880110dde06344224c7788aa1062561c18d005e00c41d049819022315a238c0a10026004400787e50042167c2d2847100260044007887b110a26ec69f881180260044007865b0c9e39ca238c0a10fde01cc03887f3002600444d4800f12b2167c2d185a513222604037845510e22654561835516aa26040098011001e19644a485cd138242ec30786290259063663b865b0a3a004c008800f031a26f41b08efd08e201c440888851aee37446b786970d92077466b84871b130c641a44cd78a3a31dc32d800f002600440c689bd1dfa20446bb86970d9207741b08dd1110a0fa42424811801e004c008818d137a3bf466b8c770cb614741b0896d06d22654423847100420d2c4bf8977004626d41fe88691b0a09dc43389490d2e44244ce8d8912ce0f7c0738c8f18b217ac21188109b130fa41b4898100e201bc03990df02462b0c890860f0cb2166c0504cd78a3a003c0098011031a26f41b4899506c225b42388021108625fc4bb87af19ae0f7c1ee89891ade26d48378b2b0f721efc59089a5114609945e8804b0e5e1cd426a8d8899af1ebc63b865b00260044007818d137a0d841b489951dfa211c2388021108635bc4da83fd19ae1ee44e089a522122f4469b8d158e6a25ba63bcd151a1a26740078013002206344de8369132a0d844b684710042210c4bf897718ee0f744c490dd1ade26d45958f130f721efc4d2826517a21cbc39a84d520b22662789c00f002600440c689bd06c231dc86e8d6f136a2e7478950dd9a2a261463b83cf001e004c008818d137a437c1b0896d07ba26243d78f130b4a048c89080a09e272604037807100e6003c0098011031a26f41b48d15130a0f3c86f8ac31dfa35dc32989b51b0a252263bcd15130a003c0098011031a26f41b08efd18ee26d40918f1307d635dc6e885a521b93c4e0078013002206344de83611adf3bf44428dd110f131de68a89851a1a26740098011001e06344de836106d226544c0807100de01cc431800507da437c5618cd71b0a31dc4334cd7801e004c008818d137a0da44ca8b2b08e20084837836119ae25b268acd0d133a004c008800f031a26f41b0896d06d2265477e834b07be039c647838b07120b9c42f885b110a26d468a8b2b888a2caa68ac00f002600440c689bd06d22654238802120de1dd41b0896d12ee008c804880d19af1efc68a481b87be31620c6c34b002600440079129224a0ec44c08efd1036043c3078c3d136a335c0d9860b0c2213540c683af08e200845ee8d6f0266) (q (ReplayFast.packedGroup 6 0x1202783c149031a1164700c12b078d37260a4818d08b635dc6e481d7078d34360a490df1a1a37260a4818d08b635dc44283c510f20c8c8bf4d0d958605240c691651e8d266683a89c089f7060c32943fd93320ff44ce80130022003c0a484fb2006259c25e897f12ee004c0088023001e2b0c4b680e7229e17ac2f485670ce620ec8798b4489f70ff40a4818d09f60f1c091862e93530c8c87e44fb8292116c56191650c5d0ff627d80130022003c0a48baf12da0ff421d844f08b626544da886b0d36252483a909487fb3724009800f00223c1c4b38baf133205240c6806f078e0f14095860103da26a44da9159137641d46868949030a196c34d89c5142226544d683fd111238028acc8471e8b1214240882d111526a60a4818d13520f12783d18d029126a643d8881110e1c6439c49898452369c41e8b4489f705240c6802d00260044007803109f62624154826104ca441411f89590042379c3699159136a1c2c1e387af02560284359888089f70634017803122ee26647839179002600440078229230a12f44e084fb16861bec4d286d5231e25c227dc22906ea09dc4cc8149031a004c008800f0eea46444d4877b1376222427d89a51e8a0f1c1e2823f04da0a041948e59091207240504f4586ea0524227845b132a3d144da44fb8292063427d823f078a10ec22d8b531369464600780130022266425e89c104ee05240c6918f12b246441e2823f09f72f4c27d8282a3230524227845b000a26528c7c99902921f5c3728727047e0a0c0248985231b18a480151858452004c008800f1f0a1bf45b487750da21b544d289710fae3c2439384d5047e140c14090ed8b520ca44194f0784ee45e40098011001e008487689c1175e25b41149079230a1dd43c387850f1226ec83a8f07231712c436b86fc9e0f003c0098011129225b44bb8023231646341c5838f107e0d4c1a88191033e18fc32188950b123c1a8c6c14900de004c008800f0336038c6458985129a437c0c289c4a317003c008801312da25fc0118c75113e242c8c49187070d46264bb802306a60d4457a5187801e004400989bb086e21644428004a30b004c008800f175e25b48c1c229031a451437d50ed831a00bc01884bd21da3e148bb50ed897a004c008800f0f122b0c4b68229168a20ec2f480e101d243b25c4c10f1711177e44081d70bbd460641f8c5ca2fb119443c51658292113c4ca8011001e004c4b6917d06554426008910922c945fe2d280a0a2f71f6c3b55159805a00c4154823f0292004c008800f0042379c8ac5179a2f226141e78011001e004c018818d005e0e644b683dd131245ec8bec14921be063403780130022003c21d845b089e115c4da8183014221ac434869b1292048c5d083c9135209943e18958a2f705240c68f46a2f30f3c0c6802f00620f7c8bbc39f131945d632785a50ed545ce3f786af110145c60da81b710d545be440881d10f545b61f5916b82462e928b4c4651101459e1908270a2cb0c8c13851639cca00828b0c23f0799457e1a98840a2bb09c41e6515b910e31fa8acc45b1369455e2b386c4a2ab0d648a9c5d11081454636785850b75453e25e8c55229b20ec2f4514b8ce2213a8a4c4b70bc9451e333884ea28b1b4442251438b9a199c2f3512f8b72204a894c6290bf544963998726a2472ed4781511f8596108288dc6050a45443e2c68708a2131fcc897510796ee256287ec31b0ed943c65b28254a1df0b2c3b950dd8596119c21050bb8dae22524c8c6d312b1252e64490ae8c37186c6dc4149831a00bc01881490742263224ec7b3166d11c6137872e83731dec7514149932206e44da8471002600440078149093a254a46dc7c9164112761fc849d2176252c48388db04520f541a6838b070e066c21b806505c60bac14391131f0a1b5c81590dd1da212f430f84ff03ca1b3c366869b0cf9437648d88a3009a039c26050bb801e004400989bb04520f541a6897f12ee008c1c58387205642ec889883b0db21b5c57a80b901c202dc4e090ab20ea2c844a4869b10ce162c32250bb8336003c0088013137625fc011877505d610dc48688b50f0e26b46f7c88910b1127611483d5069a0fe44bf802320760e2c1c3842f1f762bec63a88b111fa234c48f902b093a039c06c816d1bde20ec88986fd0f0a124c2608ed11ad20cc2815c449076207044354fbb8f1e3e142f0c563109512761ea8229069a0e1c217838b07f2234c2f0849d1e9702e40b6449d87aa40ec011834d070e10bc4bf884b0f1e22c44638d3f135a004c008800f0ef625c48878775071606344bb8033005e3d2c4e080ed017a02dc420849d076242ac3688949087640ac3b5841b0c22192c2fb4f4b8c2a1d2c73e45e187aa08a41a68387085e0e2c81d897f12ee008c2f0884922263e1436c86d70ac62bd405b90ab1fa105260a48fbb1e9537be1a689770046210486086d715ea04446f741fd885a07f2800c4491f1b044c1d84f7d8c4e17da7a5c149037226d44c88f4b002600440078f7d0c3e188c4b789850e6e40027bec3d5069a25fc4bb8023109e212c7278be3096610b43c7911a9e97004c008800f062334fc010414984ee26441ea834d08e20fe40dc89b50026004400789bb0292259c7be89ad11120d1c7a5899d0c3a039c42d865b18b2179c2f5838b17c612cc1738311120e) (ReplayFast.packedGroup 6 0x1ecc4068ea30df62cdc3a78ce110d2266443f855d03e60c1c24881c3129a230c6bc8403127226824d6c65b133a25c43458687034e27044a490cd0b9a1a6c4a690930c7a21ac6a78866933b003c4d6894715c61e6c3ce8795008a00fc04c899d0cb61a2c58181ad138213442e38949073a0e8430a85cd046e0a6c2f28525097a25ba4cec00f0f2a00844a38ae30f3a1dd442d8885133926b600787950042210c1b18361129a26f44d6885b110a25d42208869136b1ebc3dc89f112b126b6007834b128e2b8c3ce8097013221543458b031382252459285cd1d821ebc6c2884112ea1b4c3f48958933b26744ba49a586c611ba4cec00f008601044ce89bd06c20f8c1e4499d801e010c022899d129a2b6c3d787b91caa25624cec363133a0fbc11b83a1035a069442d847315b926760078363008600fc1ce8bff1dba06b40d28219046e270442d8add0e022d0c23b84bd12b234541554999801e025c5808c64932b10444c6c1f904a9261625f84b715d125fe340885e8e531b943eb872892ef1b4c28e818d0bbe25da0c6cb4313a206324bbcf55159e0a041728afa8bbf09247de870a8a3b089c0c6c21f15d505261f4844f1cd10286007804300820d2c1a6834f137a31ac4a6406f84460d441c5402d88b6008e1f483ca801f14740a4802d001e0fac4c240138dca1fb487b400f829200b400783e3131900463f48878801f004c008800f132a2704011822b029200b48bc80130022003c1f489531ef62534037903b137501be0a4844f031a01bc0079075138a06140e781c7079a08fc1408329065a3b3c24340718e662f42011c00f002600440a48071134a00b48bc897f00460fa44a9822901420e3c1c38c8b01c620f441f894d0df61bf43ba856518ea46248c5896f0bbe32ac3c28971135a226e3728eba814345e40098011001e00b40a483e912a608a44ca8071134a06344bf802301420e2c07180d9113620ec37d86fd0aca124c57d88b111fa247c26080491da20a0c17f833120f22c244b8489b80260044007802d02920fa44a983751332460c3ba884112ee008c36c86d7113624348c34999a2f2004c008800f005a05241f48953045201c44d2897f12ee008c4f2894d089e266437d86d90dae3eec5754999801e004c00889e5129a06343ba88490f0a1dec4d68971083610643eb86e502c60b2c3b5852d0c8625240bf910a814345e40098011001e00b40a483e912a608a403889a5031a25fc011883d107e0d3c37d86fd129a1dd42b2844f0bbe21243c2877b085e26b44b8841b083231d43eb86e502c60b2c8c4918b092225bc3218ebf129213a40bf80a08bbf0044009800f031a26ec2ef88591292217c442865b20b226d24cac02d22f205240098011001e039c1f4895304520e2c1c7883d107e0d3c37d85e705d621245f4481189ea183a1ccc66d109d01c63698703005a05240c6806f0026004400783e307d225b44a99113073201c4408894d089e26540c2841a932b05240c68011013604ac8ae4811806626d2039c6a510d501c60098011001e00b40a483e312da0fac4b383e912a608a43699179222601cc03885df8026004400789bb20ea2674073838b071e20fc1a78be887fb04ac1e640718292003c0098011005a0f8c4b683e912a645e44f2894d089e1b4c889877b12e20e644da83eb12ce08a40398b690aca063420c841b059605fc050857f0d52152403888110d4236da1ccc14908b6004c008800f005e26ec3c2877b135a25c444387d910f100be442802e80e3004c008800f0da625b44a99113045205241d2897f12ee00cc03980710e1621a41248b8480e31ee403840738026004400782eb20760e3c4dd80e7133101c64bf89770f9e2b3c4a187c304522da42b280231ede1e4c21780e3071d00ce4318004805f34c468c402d829206341fe802f136a116c1e383c500e20e64016887910f6075c884402d847e052422d8033005a004c0088073001e221c4ca895904e22f4c04f84d50bbd26566f58033005a01cc30088810e461fcc2efc5c70a490e660a4802f136a116c038818d078e0f141cc88870e7609b438c888103ae42d40504399829200bc4da845b00220ff4038818d078a0e644d6873104e20c8c43c43998292063422d83c510061cec38c887880e3004c0078011031a052401789b508b637944ac86d3078a08fc1e3870b0f5e052413085de805f01c41fe80130022003c0178d0d0e6e1cd48754031a17a0082017c0130022003c4a98995004201c43c283fd09ee45e40c6897f005e008c0188d3f109a067c1cc896d20763eec8898f8500ce20f436b89231faa13024cac0130022003c4ca8952935326a41384995900601c48bc8149031a004c008800f132a253422783c5047e2ebc4b6897f004608a47dd903b1c9e0a0445a890306620c0c1808868932b01c48bc89e5224d01c60098011001e26ec5618dc9136a3c1c0388995000a34360a4802d00260044007803105524414132823f212a0082038c0130022003c6e489b51a1a05240c68071089e271420c83c5063608fc7048485090222241a4802104ca42566f389589e0f37244da8011001e004c56183fd0292343478390950876113c4ca80050e6e1cd48838020a12b01bc0f68dc9158605240c683c521be42544ca50df831a01c420c848509020c6c44482930691425600290038526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47144254d1fa38e287444380b3016202bc68f8834a0af415c2dd51c9927a16ea8e3cd3f238b024404780930d56198478551c38cce212a8e0c67118ad46fe25184d09b9b37344334c698122023c049806d0d2e181c305869b18d2129c785854f0ca61bb40678946a37b06046e78656a377060432b4d4d816602c43ba877b1a9946e625184cc98df02c40578c6ea36f128c7bd51b58e1a2d0a69dc34d069e34ec50051b39c8209ba82ec35120b9226622387c110d90d7e44c835ea36308fc39551af87c2012409c4da787ba369a8d6c6531e1546ae08085f8a3531bf441e838aa34f02344778252a34b02c40578480a347113c8d081a515b946861f1839ca33f0d1c418519d86c610628cdc7770e9d339630c8ce4881b2b34206519994d22a246298a82a32f0f248b383c6a32b00740835193859a1dc28c8c8c312d5463e330869b0c8146361b78371137941b6180906c8f17212c427878b085631d28c4c32508de02743fe51878d5a05f432951858cae193c06585ff0bed21862e98860a3070d8c86f517f89d62d7c7f0872d1d0e04743748042a2f30d6c42051778d3618546c285e5097e12f4849886b09661b140dd830f15c93bb6322863d0376064c77651658e66458e1318726a2bb1e3c64a5159884e10b4225890f18e9453e7a686c50d9216b40cb8b4c91db22145e7910b11da4422893c45f10f5442e44290ff8fea43fa884ca01002e005400c89bca20f1d5c5af81d7025944164448347107143f61b386e506ca27c41b083631d8215bc25287250e5e09bc879c7330f5943ae30c914ea1bf04041ce50ad805600a438050a3a2aa0d5c44a50958de6431a604c44115b60ebc3d78c08a0eb03ec0818184a02727d400b8019002a259a7eac6730d913f3e3d88a609877146461d4fcd9b0228727d3c6e50fd22f2a007c00f214538a60078e289e1f003c7874f9d801e404a775c00f1dd53b1e0078fcc9d8b003c7ce4ebf801e3f3a75cc00f1d8d025e00780969d47003c7624095801e0252020c00f008130e60078c388133003c04c4043801e010a6edc00f1d710116007804493e3003c4f84bbd801e2ef26cdc00f1bb52bbe0078aee9897003c6254bdb801e2f6a626c00f189930ce0078c329607003c5814b27801e2c9a03dc00f00f52b8e0078ae29a9f22940274d35834e1072632c8411096393c24986750ce22f924c8c00f008a366c75f8d3518ca1dd401f8d4f132214942ba8ea29a6b003c69a885b18ca3dec2fe8043008a210c6cd872b12b21dd401f8b4304323e9c081896d1a32254c153847b05513e9e0078043008a210c6cd872b12b225bc6328775128e2f6c57180211bd625c26cdcd351b36216a7bdc57909993c1e26685fc9b37003c63287751086010c0208045104600845a7896f0e7216e46cd872e9d7f003c69a8c65128e17d42568ebf17b62b8c767c02118f625c275fc00f18ca34d42fa8579099a12b42fc8775008a00fc081896d10b63a8c29486f91f0a1b4c4a9873512b13a8e0078c650132209c2e34deb8f6232e26e4c56f0a9d36de31681049323003c4218043008a12b428c86f90e5626426a7c85b1a6b003c02080451a6a2d3c4b74d35801e31944a388551896008432d800f008201143078d158d2e34da632c00f00820114632802110be196c3078b4f0d2e34dc4b74c65801e251c6264b018f0a2d0a40bc00f00860104580881706c20f225f4c1ad0d1e17cc2f7852295871ebc56d49b585de0b3a4ccc00f1369205e0078817110a26f44ba8999129a01040228bb31af926665808817110a25d4561802106c62ffc1ce800f06c602544a3899910be06b4632897117d210ec43487b916122562686c6150bcd2fa6007836315ba10645f4818498cb003c4a387b319c221a434d843b129210645f4c2ef160526661b1899d13321ecc4b84b01801e205c44289751586008404b83f107c611cc4de8c65129a0d8c5f4841910be26745804be9801e0d8c56e8095128e2fa40d3818508322c0c17783a098cb003c021804508822b6c5bb87af0f66256472a897097d3003c04a81ad020e1a044a481850d362b746be894c902f205c561885b10b2267417a8b638af61e9a40bc85b001e205c245894717d238a4561809510b215ec3d382f7074607b40a98eb8902f003c4a38be91c5225c45b1843b1586008401a894512320f3c1f783f107c6254c4b389bd10b21dd440b897508aa25341aa86d510821bec37c849317760ec413c821f048e044c060880f112a1ed46bc4be9801e2d8c21d8947006a251448c80751f4e25245d7848b079e0fbc1f883e312a6259c4de885b10b2196c6ed8817133a27044ba89710c46173422a85e7129a036c1aa8bbb07623d6c1238243022604c444a86c90d9e16146bc4b638906121c1f88b63175f06ac42d4b63801e02540f64ac391122b0c592c7a110b12b0e444885b001e2b0c1f78947186625244448ddb1382173442c899d17b625c40d682370daa2d8c1d04ae9835607b2561c94711122b0c1a3834510b2003c5ed8e83035a216a561c00f11122ef424549ad87aa34d24d0c5852159205e007899d12e2218c0218045012e02644d0884306960d8c1b0894d137a11044d6868b0d0e27044a485cd16aa2564397872b102e1ff24d6c00f12e2251c5ed91629343003c4ce89710eea251c01a8945123226b45ed80210daa) (ReplayFast.packedGroup 6 0x2892663c6d10c0e135468f80b30e1e1c2403691bf015a024c3818b610a56129c3058f5d023a28044a3824b0dda27e450c87370f622872634c159077f28840a7885e8343347c50686150d2e1c0c68f8a0d0da2024c0d08a09168a2d841df860696c3129c27a43bf8e06347c049870d0c5e1bb437591d9128d06867f48d1f141a1a5c03691bf0da202cc05880ad09ee476c10c81a10df212dc5b083bf0e1a331c37686eb043e07c40fa894713f21c3c26a85250c1e46b409482a314020f3c1d943bf8f5e1a5c0ac8a21029e31a41df4cc789ee2d842c88697029e1b444dc80a30122023c4be80930e1a1bb43758947016a322444a892709ba1c3c1868d790d3a36c4785875d0c9d2d8634b86d1137225f4384870b09aa163426e81f10c0e249c3868c890dda1bac05a89468343476c68f8a0d0d2e1b444dc80a312fa1dd417481a10e121c2c26a858d03e2183c303862b0e1a27d437686eb1b62251c0948a0104a23f9a0d0c1591442053c3ba91db05d21bdc68f8a0d137202cc05880a312fa1ebc2c88b6100c61e1c2b38a1d0bca20cc66387370ba228944fc86a10f9e087c0d04b618b22476c37b877509ee347c50686970da226e40518b610e1e135430391cb124e25446d884dd159e12643e785e50cba1a9a8edc1591442053c36891cf995e1bea6d8c1591442053c42b86a11b612d8618691cf16c21a845124b6182b228840a7877516c1473e2c881591442053c3ba88571372028c56791cb18d236c28e5c1591442053c3ba88570c5627d46c98d1f141a028c4be88050f123dfc6648afa9fd3347c50686970e061b444dc80b30162028c049810f0382182c30784d5094e13d428887090e1e18ac3d78591061a27d46bc88cf1fd21bf437d84b70eea321c4198119143a02d46c086ed128d3fa611f8d1f141a26e405880ad014625f410c81f1054e3fa44fc51b590ae1dd43ca91b4a37b222442d51ad8e061b44048823f04221c2c13882750f5e1cdc1e18a1d1102379c51250b9833e0e22766c3cd052a0f1a68fcd1f095a35be0ac8a21029e1b446584d1f9a3e0564510814f0bfa17d464986ed0dd6251c04980c91ade3b346b8c88510b5347e0ac8a21029e17f42fa8c930dda1bac4a380cb0cae1d744bf4cef82520f320acc14f02b1320e0c0841e82b302c40568d1f190605646b886150c46472c50689f50eae181c30590671ebe03d450a84d5094e143c0a18a01128e082c5e982ad19dd35c66418d71141a17d468f84a3095a056436886f90ef6286437689470192182a6b8c67102b2035c2f381591a3e19c42ec8091011e024c2e6884b1e161dec3298a19237a391a0accd1f1906181c253860b02b227d42fc8a0d0ce21854048808f012635c44a380cf0ca63c2c2e6884b18ba1dec4fe91bd1431056668f80af190617e45068671015a056408e8607094e251c6b8c6ed1ae1366646380ea9907184468f8091011e024c6cc86e50dda1bac4a391ad079e473c8138c83141a47644fa80e722863c2c5888a05069e42e28ecc62b023a20428ebc78f1095320e0498091011e473c813806b1b321bb411d8c830dd6251c68f85fd019235ba8eac78f0cd6212a6b7c6eb0dca35ba641cd990dca285436880b3016202b403684ad23721be437e85190eea1e141148a1d13f2320c41951cf8c2236648dec6eb0dda251c8e791ad108601ac1f78237074146b637586ed128e46b48de51cf9a3e0244047809301ae032c07d8653141a450c78551ad9a3e210c048808f012639bc1ce8a0d01ae032c8a191aca37b1b9450a86eb0dda251c05a87411a3e210c3688091011e01ac0499027047646f43c2878f0f2228748e789f904e20f744f282290dfa177c2568b4123a6123c25b870f141a092c2fe8a0101920f228e9c97d014622c44dc91d3048a22525a0c42f16820e3a8e9c9b9014625f44588c75112a23c41a891d18576080a8e7c947016202b40488093055a0a8c39b827509ea4716094860ea37b1b9450a86eb0dda251c05a8d1f0da226e405880ad01460244047897d0126212c37d86f91a3208ac11184ad0ac627e4151823f0e1e123c57a8c750cf619b45068f0b0bfa032c3294d998da246f268fc6d11b32347c37291bd94321c347cbc77b0df5347e68f8a251b321a5c42180b30162285485e8a1d10ce21ac5f087af0f8610ec50c86ed0dd6251c8e288331d9a18047cb873d239a28046be91bd1409473642183e9078d3e5e0588d1f144a36643088a15217a2874059869710ce1ebc4358be10f8628648e286011bba20cc376843b0f9e210c4dc80a3012225f439b89f904e2189c3159039079a28344fa8a011db619c42248f971095471621d88430da226e4051897d0eea1d7c425884d0df21bec0cf82e70ac610647938a049b3347145048d1f144a1a5c368809310d610ec8e685f5141a31543bd8a190dca1bb437584f5128e1834094811d140235f46cc8a04a39b01b48dc51cb941201b430c8a0d237217d28e2d1c514321dec8658c6d1419471e31e874310cd47163728a151a3e289485e8a1d0dd61bb44a38697016602c476691c50bea17e406580c90cae2d3c3ae87630a1e20ca8e2c6e5142a42f450e86eb0dda251c05a86d1137202cc05680a312fa01b450691bf0c2a19c4291852b09aa1cdc6ee87090e1e27e45f0886b0d921f3c1229039036a068268fcd1f0eea)) (q (ReplayFast.packedGroup 6 0x2c405780ad00d601a41f58cff0246055c3158ba501ae042c5048a050036033425e800504760f1c2f58cad055a10ec3388a150e7221a451088891b4134061a58d3b069a408450049a58c52269267cc34d016202bc056838b01ae12046808156934b024c048808f0342409c05780ad029e26925f6c0930122023c0d09027015e02b43088615029e28344d2ccfd19f228041a689a507ea3ec44fc49a5816202bc056815f021e35d20d0c15903422804449c361108906865f681a1144228643bd86d5112628344d2865b1aab1bec37c870d21392fb64d281a11442355450e878517da1ebc40686bb10cd35565f687af230621a44fc843b07de46925f6c08f0122024c0d08a21134a1984785865b02b201a45f687730cae478c00e8d6d0305344e25686f897db0684510808f0122024c4d286611e1605642a58db4934b224c5068d55034228840ac884b18be1dd43c2878f0f22286450e8d13096626941e7847307de0f8c4fc8a0117da281456e918306c610647f8876a97db2f8c4dc80a312fa3f0456d835518ea37e459049a5912628340d08a2110c602c40578091011e01a4049848108762694435839d029e1a5c34d80fb17da13ec7854d55815e02b430886231aa9224e0d08a210ce234fc50e806d00d2176434a8159015e224c1b18d5b14022fb45fd89f91096317c3ba8a1908322b747f8876b23071ebc3eb8d0714293fc60b18091011e024c296918f23ea3c2a5f6c091011e024c21d886910d61ebc34b869b1e16194c20a81591096317c3ba8bec9ab70f8c8ec489380da01a40d085d90d2a28843388615016202bc502889314020f8c7f887af1ab53fc669f8a1d02b226e405980b1014625f4689884b18be3f043ba8a19204620cc3b691fd1d21224e5028b2b10c602c40578091011e0e9456d8d7d08de1a7c44983cf0901224e22083550ce226e4051897d10963f048238df91fe106860a7885f2306283405780b1241212041e783e314020fbc4fc84871112287490389f51372028c034897d11260684113821f241a0e8408380cb0836281456d8b2b241548364dc80a312fa0d2c1b19001140a2b6c905d06f0f7e3f9a0d0c7752306283405780b1241212041e783e31402056437d8fa9168620f45048a1503420d8c56c8a0509ca3022449c7752306283405780b1241212041e78487111228741f18a0107de481c4fa89b9014601ac4be8219072208dc37d8207107620f420c8be3140a2b6c220906f0f7e0ec44498acea413218c0ac89a51089481e8c18a0d029e218c05880af07e212044d2839b073a086406b8caf016602b48758701168628242568a150c5648062758522934b024404783611349460e43180b1015e0244047920107e2437c8c1848106c211ba900c14f10be053c431815900d601b48de87a7240212b49045201829e218c8de806b00da1e9c90092030df21c0441e86d30432285490381592413361c9048e95128d482605880af0122023c74785fd06c20d8c1c9846f0901481e0ac85f107460e841e783e306c62b645008a05093e3022900c14f02b217d490084c51b69481636986f8a407053c6575201829e17d403684cd093e023c0d0860d06c2311a8ffc01d020947f6048808f01261a5c34d8f0b23ea194a8fdc5670ac21b3a8fcc6a11af1402e34f900aa3ef08dc1cd51f58a96478a8f9c6d30e1547c632e86c8a3df1dec36a86fb23db08641cd51eb8cc2317a8f4c205046d479e3c48c74a3cb0ab415582050475478e047806923c6006c1668182a3c70244035894703020b3a8f0c4a509e9477e0f886faa3bb3dfc452466b8cda19ac57d51db859e1ffc3b651d9889e46928e5c67b109d12e633c84b90bc93c061e38f01079546d63ba876aa35b10ec6084fcd8f822b426e6c3e91bc936c63c291c2913b20ec36b86d9113a17a26d7c1590ca621141b18dae9adf0d8c1d04d398b0a16444064d1f8a96193a66cc04f0279331e3978725052a1cfa62cc52d0c9d2fb63b68a18965b28141b481a1908a056668f8a0d02b2282425e8d6e82b306840ac8a1500da347c8df80b3015a14ac3898522834306844fa8159142a1b94596870d1a3e28343688c1f19b12cb60ac8a15023a2cb20d0c159142a1b940368d1f237e02cc056812f0c5e13ac29287311f9905660d08a2502b22884253c14f1ae1068625381a102b228840a78dcd143a22248da44a79a3e28340ac8a21029e1b442538a09195e31523aec3df18b2039c5f644a782b228840a7885f0da2347c03691bf016602b429184d50e1e1c243ae8605094e14ac3818159144202bc66389f502be36c437787951a7136c60ac8a21029e01ac03686ed0f4e208c42d4cc79a3e28343ba8b4303e21b4437c84b7097e13dc30a8091011e01ac049806d198e1bb450c87a70f861cdc51289f90d56089c785889d199d331e68f8a0d0eea2d0c0f882190da21be425b830d047e18543818159144226e405880ad014625f437789470f2a02d450e873b19121eec13b82a3114a23ac56783cf009e094c634c11303c204ea3aec1a10e0601b468f91bf141a0564510814f0da202cc05680a30122023c4be80930c0e182c26a84a716c2185429587090e1e331c4fa8c690eea1be425b8db10dda1e543ae8947143a193c05a81290f763c2c5008ad50cba3fa60f086c89b631ebc035806d14321e9c3e1882310ee) (q (ReplayFast.packedGroup 6 0x12f44fe8a0d09e217d456c83bf96121c3216ccb2d14020f641df8a090c4208fc0ac8c670e5e1c9c26a8cad0e6627e412182470092142c28485ad0b6612c44dc82d9027526e64dc80a312fa044c0888ad285b3188402481a11372028c4be81e103c62b3c0468afb1912245c113811106b23b4409c83b105c60b6405c840f089932b611f815918ce1c9c1df8a090e0628742dc873f04ee32b450c877719be203440a8cff05c20c346d0c25511d2364e47d832e995b08fc0ac81a1144a319c397814f012601b465687751a271dac3b684a50a9a1aac8f18652995b0efc5048621143a16e411f815918ce1cbc26a8b2d14020f6428184bb09621c9c39f82770e0626e4051897d101a20541868cad03c613c467f825511d62bec64482e3016a42a44a38e9513f933fe36c91de99f326e40518c86995b068438183bf141218845968a01143a16e411f8159144a319c39784d507b2142c3a0880d061a326c28184bb014625f436686cf026e1a5c69c819d10ee22043ea888508aa258c5108a051dde2bea64dc9b90146044c09986cd1a72321e8c887d4894f06842538a2498cf068451283bf14121ebc3ef87e9143a28645f6c5b917cf1ddc4064b2d829e06845128091011e024c5f68be7165a0d841b4902718ce2812596cbe701260244047823f0342289422d83c507c6409c5f6814f165a319e0d08a2513ca35c45104be7847e02c4056806b13f2319c1b0836b04762f9a633c9f9047e06845128c2388b630fa5f6c3cf07c20f7c4fc89fd08b60d846f249a5895a14aa1dfc1590342289411f83bf143a2694275872b0e5e1cd43d787e913f2286413c8777101d26560ac81a1144a0efc50e8995016602b450c8d8118f612b490049a582b2068451283bf143a337c50c89958fd23f6a1dfc7df18450cae0878b5e8343024c048808f0342409c051897d134a27d41ef899513f208a4195883b107e444c37e83870716342417585650926038c03388b52406248c4818a2109821e14024905f1da10cae1958a150126024404781a1204e26544fc82291372028c4be83bf1442393c81d8fbb218222c45f6883d06a6444c44a87852316287464d8a0897db25f405180930122023c0d09027134a27d41ef83bf144240ec727899513f23eec45890c1045226e41c5884101b242ea1dfc14f0126024404781a1204e26544fc8229134a27d41ef83bf0716342406b8a0d10be3e242fe43bf8126024404781a1204e26544fc883d2406444a195c0930122023c0d09027132a27e468c8775077e0cac0498091011e0684813899513f234641148b690aca1b4c4d289f50c4626e4051897d1c9e40ec85e90c1108231d4033835315ea24fc247918b0e121f347b785bb03c21a84366432b8126024404781a1204e26544fc8d1904522da42b289a513ea0f7c36985df10c60cac41f8493070e0e2c17580e301b2474c901877b144126560498091011e068481389b9014625f45f683f91656319c4ca8c87140232b45108ff91a762c82656c3e90e0602c40578cad10d6219c21d87b91b261222656c14f016202b4048808f00d601a404986970d363c2c329864f0306006c094823b0c16183c156851123c1321e5f680930122023c0d09027069e2654369884118ce26944fa83df191e2cac4dc80a3088235f456d83b117761a6c6fc87c3190e2b3c24988d511e61bf480d9087082126565f68c67134a27d40498091011e068481383df191e2cac1a782771372028c50a8cad140211046be8adb07622eec34d8df9159e35e446a8b6520362652656cbed18ce2cac0498091011e0684813834f134a27d41ef89b9016202b4051806b12fa0fa46228cad0e6a1ccc10c823b141228741c5918b03de41bc06c8ad298cf02c4056869f17c235f44338a1514021efc622873314392fb60498091011e068481389a513ea188c0ac80b1015e028c4be8a0519f22884727903b17da0224045869f176a2f042598be110ce10ec33a8a150f5e1efc45a8a1d122e1ccc2258bcb09021c9c504823f207e04cc6334bed8126024404781a1204e26944fa8cf9144240ec72780a312fa344c3c78afb19fe2fb45004d45a00a13fc27e86fd0e1e088c1294d3b8f9e21a418591f299ff0f7c4dc80a319fd344e72783df1372028c4be884b0cea2fb457d8a0119ff0d34800911899f309dc0498091011e068481389a513ea0f7c05880af029e2fb4500834d200233e467f8487111228746a280d701ce036450692031a02344c4078d3b1ab708ac17183869a27024c048808f0342409c1a689a513ea0f7c80089b9014625f46fc8acf0bfa3f646894d458126024404781a1204e0d344d289f507be400431189b9014625f41c583890456480c6808d3b101e20546fc8edf1af2065c0cf88a71c8934ee4dc80a31ad237c2680c5b10f7e203267fc14f08e6216a67cc0930122023c8138bed14020d340a780b1015e02b4035806900da120421d83af047e0a8c10c823b12f20e2c684801b003e0dbc20f80d7141a061481286271e0d2fb605880af07d2113c24049a58126024404781a1204e2fb44d28d01141a04bc4dc80a312fa33fc50083d517c633e41fa89f904520e2c07480e10e9621047ec88cd11ba045c0f290ab17822b3a67cc0930122023c0d0902707aa340405880af015a33e410c822913f20a8c11f8d45075d33fe50681a110c6) (ReplayFast.packedGroup 6 0x464e0e88652a323092c127822c9e9716d425d8502837b190c31e81bd1e95463e3f28876a3071354637518188be11748135165847e47ca8accea114c144860938094a233075406a502f8b2640ba1dbc44106aa0eda86cd0bd14c543161308c3ea177097c15450b3824e05f406a50b198ea23c415b50af90d6219c31e830f0b163142752c6d51d49428e52b835514a942762b6854ea0d308a4521505f8cb2193c0d38182a07f01d434a50378f0a2a127fcc0cf03053fc6034887b1df621da6c6ca8f0c2712f43098d8c9fdf01a400a800e9f9f298c7e78a5e95db173c1118aec9fb73ec432c864f034e15cc34a4fb18b2615a42e34f93989e196432781a70aee1a527c4c26107893d962358f3c9eab1acc3f788769e7b1fc443c4f39864a1fea78bc069002e006400a89ba9e0f149c294857109a13bee0ea8b2e9dbf12b42934ec980a20ab2762c05105553b0e1918a1c9d4f04ac3054a1d80d2287273cc0690d6a3b8c00b80152212010c02083cc9cef2bfc4254c0986aa3022738c7851a3136061ba8d80806709dc0194e4587b640da184c375061138663a08ea69be31dfc86c47f986da39e23fbc069034a01ea348c7f7013e1fe2346c68d00ee1a420b5c5cd02d536d641e90a29b5f10bc8ac4d8184ee00123aec61d0eb91476014851c930b00a44c2430990c60c226abc03b1ea935560538fee9a9b128c7384d13908639da67cc9a31ec9339e36a919a995b184c78b4c9b8b4a3b0a649c7e322c9268605589a0992300f48574c858dd23b22639c6ed232531be3f48e5498d30fa48904c6789223cf216fc3692189080616f820098b70c6c77d4c278b3647824dac20713692f1e06790b2978b1b948584b67895a1482596c069002e005400c895895b3309c512c069002a006400b89f0944301a45e34a1d802e3b1250cc6730bcd2856834838a941b46046844a0987c6116c1e24a059aa20f12500c441177527f606b85ea93f31aac32749f58d3626e633086c4934b03641c5499590920e222fbc36102460f9c1e441a182460fac7804159803604120a7c69f17c102c61f7839a815f0b9c17182808147083c1374093894a3b02035c207046d01a60d08a2500d622140344091978a148a047c4db0e1101a6035806913ea068451281590122023c0498a210146200c3c28995204e02bc1e7847307ea0fac4fc8a01045227941a68a05222634648d986d5142a053c69f8a190fd23e141c586711cda12b406b85f7141902be0d08a25016202bc4d28455090126960498091011e265481380a314421e148968a04932b028c510806913ea06845128091011e024c1f88d3f0cb619847858d571b5d25f60918bd8928f12f410c85eb01ae0e8a051c0a314392276166876c81470684512888700d701a44fa80b1015e01ac05183f10915028e0d08a250126024404790271922288403489f5190a0fd44fc81a1144a279405148578c5a17e2386c25d07890cae00d810a816718ac0b0406b829e216a034c0b3144201a450e81a1144a02440478093110e35341958069143a0684512888718b606845128069143a221c6378a0500d6285405880af0916121c60283e3087627e479c8a008c431f6444384a788aa21e2195d027225a28144438c6e816702cc0348a1d00d6285436981a1144a053c673888310ae1dd46aa40b3829e06845128d71144228340348a1d0342289463688871a9901a62538a211a7e0684512806b142a1b4c2538a210f0a1be4256812f0122023c049865b0ce219845068f0b0bfa056403486ab108a36bc0668104814731bc502406d924a1372035c06b094e2882035c06b1412028c3988a1d00da335c50640ad9c321792051c06b1412068451280b3015a028c3ef87e9143a28646c089a518f50b6600f84d0814705645e5406d80d628240a78091011e024c0518a1905b22654135826513f201b481382290daa068451280b3016241e437d8a1d0eea1f7c398883280db05640368d87128d01b6262806c85b301ac50482d9025e056450083d9065627f46c3910686570cac1dfc34d0765028e0d08a250fd201ac504814f025e056404880690146007400f84c509ca3a3c2fe87251caa041439a836104dd028e0358a0905b22c241a58b6714020f6419583b280db324c2fa406b877e28742dc82d9034228940358c73110a480c40687af10f210ec22d845514022eec502406b80da286427b83bf00d61cfc13b8a1d14421e142dc8c7b101a12ec3db80a3102901b627b83bf00d61cfc50e8a210f0a16e40d08a250c4228044068815060601b2310c7e902b2099422d802d0e5e1814440406d8e820efc50e87850b720b6438181a107b201b4310850b0b1e31a467c406d87b21d042dc86210e06326c1d9834b161101ae1df8a1d14421e14035806d0f5a16e4310814f034228940ac8093101a20543d783030e4a13542858503009212ec0518d131431028e051897d19be317c170867712510efe0d08a25110e068451287df0c4213dc16c8159016602c4048806d106e20d4399877513f20f84024870d0e5e26e4137801f041e13341418227077e283462a84bd1f2622724dcc0b10166068451287df106e1ccc4fc88350eea26e437d86f918aa08a42568a0d13fa0d841df49b98342289436a8a1908b600421dfc14f077e17d2386c4d500920f8431082d9029e0a0c2848229095a)))) (q (q (ReplayFast.packedGroup 6 0x474c26653439d522b029a0c2191a861bf299fc01f0d5e2b7c29d859b099a4cf628c8606a6774cec5335339a6722b0299dcd1d14a54ce65298eb32226299a99bcab314a20ee45325335957e2ac464f8ab6a66719c42f25331956e293c84b8a62a65f0d0417c4af1989e2bc2996cabd19be2ae2995c39b07420fcc08353298daa1bf2993d079148d4c961a68b0aa6472af463d8ab8a643298c63d8a60933326643dc87b3178a256298fd2ad22122cb400a8f171232251401a884b109e2ed45f18d3b263b1e3c1758b4ca63701ec2a18ea2a6330d8c3b691d915dd4c5e6449315887a10fc567531387de0e8a988c1e10d92070409d530f84921f1c38552ad802e4ab2986c7850df54c2e1a3873305552bb65a28b050bd62bb42f253098906121c1f581eca60f438468b8656a60b499c1d05303898614942b484aaa4bb497403d50bb846242ea980c843073d4bfe093860ea5fb0d9c1b292cca5f718a48d552f98c5204042fc8d9b25ef08d41d152f5914a012a979c73f0e594bc608e860e9e3b059c78e52ef820244a2939c4eb24e54bb6190826ea5d7313c292528b8d6a4a2a974c75716be1ad43598feea2ff1cc48bf52e78e5e49ec5b852e5823a0352945c6b3143947161b6836b13213a6e5288c7f94763a6c55e400f801e1ad43598c7f10e621bc6f08e79108628926f0c6b50d66378413691c510860dac966872ea38b09b41e692c90c0a32126f0c36d002a09b46774c7f801e1acc35a8c7f02520db400a846b245131fe63f800f0d661ad43fa87df0fd23b8c94590272032008483c8970801f37840078c289bc3006c8e28de108d611b49464de1a38a0db4440872319dd003e007888125963784937d2cd0c1d003e235846d10e24a2c946800f01321b9c93783c30e5d003e0079286a5c70dac04a52e182464b7e1f583caa3a7189c8e952dd84c20f3296dc5fb1cf6041296cc1231ebe0fb4771826107954b5e39a84e5158d4b5639a9236a5a70cec151526f803213b493752378fe648da968c11f079544963ef9124a59f1de489652cd89e20112965c12b24e14b261fe83cd19de49c493d8f9100814abe30e8619145d0ff623683fca5574aac95752c79d861caa962c6e90e5e1f843f18016a58704ac22c83cca54b13cc22c845725494b061f4925aa57f09941f4873325714af65af92bb825249ea95ccefb1b993a263ab86270b2e3a2295bc65d18b94ad618b8834a567366c42e52b1835207b2957c1d90b4a0c94956c015003225d2955c5a503b20c9400b52a9885624a2953c45914420d841f184571fde0f22952c01725194a8e93d872ea543036c28e529f8fda1fac7f7529d8fc21f8c7f7529b81ae04e294cc8e511614a5e35a812b252b1c8c30752938fbe221c43e52918a964842947c36107ca3792946c4f109e60054022528b84d61ba400b87f31cc54a261b083e524b54a1e91a8a250e26183a942c779101d4a0e1368ec70c1d4a060d68106a4ff1fbc440527d86c20f947c4527b8dd21b9c02052798736041c03a82369b2f0f846cb52778e4e09b456c527585e60d22939c7350e5949c63f987f51fdd49be771860ea4db139c304526b8c2a3332934ca7d14da2a6c0a48a46a4cf0d9c1b28974a4cb0c541a452638ede1dac10a82ce91b71f2c46d526187d62e9292fc45f10f1497607e839ca4b709941e452598cce190a92bc82d10460be292ac6530c9e05e4929c54300f549464ec8c5a96c7216c17b8b62a0ff08c41cd466ba0de19ac83f90998f7e426283fc4450a0a41fc590878a8cd741bc282886b176a1a945908acf0cd61e2a164c2c9002d493e21d8b92a49b107c0e88184a49714bc5a65249a0ea0e82923c44f078949164348bb518a1490e1608418a417105490552418fb61f7400a523fa47e1bac3768952a47f1dac3b8831f0fb6406261ec0f510ad01a60348c3c801f01a40074e2980d238a2787c0691e1d3bae0348eea9d8f01a47634ebf80d23afa75cc0691d713a8e0348ea2802f01a400b401580d2005200cc06900313b8e0348ee29b3701a46cd4aef80d22bba625c06918952f6e0348bda989b01a46264c3380d230ca581c06916052cee0348b3a964f01a4593405380d2014a02ac06900a92cbe0348b2e80f701a403d4ae380d22b8a91ec2eb130148ee2e785d115a948e61158b4305d60e1a91bc4e90e5948d60348a1d002a006400b80450e5933de1f68cf6a46701a4341867f00f548c61cf8231008148be08081ab0bf13e5e36a8f96a45b0fb47a3522b85ee0e82914c8791d860f323d4c0691b361ea2913c5790af617f2912c2f707453a0e07e83f11d05488e0348ae30ed94886303860f0c5604b280cc0690032406277dc06907921cac77d8726a43f167c90ec65916e2193c90dc1a71ff14866064812c89530764254521790861cac7439215864609ba909c67f0cad48463b8876b063e0b3a907c069002e005400c894ca41b1dac906876e918b2314466520d8dda482e18e82cea413166c252854ca40f007c2a382d0a40705cc3294b5b8e6a2d6a900c37106de25b28fec7f5110145de6c2865d0b9a1ee48bb4ff9839e3fe28fac77914c1464e0ec91929b5b18646d651e3809614228f0c6d519561dec62f87cb0df645740cf82e715f61a8456751df88762ee28ecc179083d474e2738606a34b1f0c5304ec58e6e3b128cdc3d914a9) (ReplayFast.packedGroup 6 0x4f8653e8aa30612296a9efcc7114c6315c53053dd8f5e1cba9edc3a107360f9c08353d9835a0e829b8c09d26e14f5e1f293a6a7ab0f9c9d353d398ae25c29e8c36707414f3e2d28018a06f40dc4254e058586005c3768e04a7870d848d0534f9e2e0054188447188e210342bb907b269e076432386a9278200647f784d1169e13329a7c40d0aee41ec99e857709a6223c34185ed26d521d69b6884b264511c6256843b08e2103443a8681269e4f0a9e6d07b0c1a1cc494e91b90e5d4ad619292b4a793099439753c5800a2a0c54393a51f2d4f0e20688750aee41ec9dfc5ed0c0d4dc604f846ea6d718247fc865888e31aac238508d9e2e06e600c8017002a06e228bc6d10e5e350a238c40d08e2007425091ac88e321d420692330d0215dc25684cd0a1e145c22e936b0cb6116c8468c3d0da2350c3f98735041e11c2846c8870fca42329b5d2ab1a2e00548d652ab813a074468b865890eb10342bb84ad189e2bc49bb8c35237e007426588750cb21aac0ec869716064aac00c85a526d64d061a28c60a5572c0c19283210e5e0c5c18e934105f121d62068577237e30d49bb8af1189e10ec2568875269e103461a8c4f003a46b62658658a1974db44254875803a132c32d865903b221cc43a86af1442006439783171a8620d461ed36d10962c72265c1a703a2060a206d1ad2556464c20690cb187a4eec9b884cb08764f0c26293bea787464c21d888f2796169400c93c4a35b1aac8654c3da556464c206937109960c9423093c92796223c28c850f187a17e490c8b4ea1974aac8c9840d26e2132c2568d1f162249543278097013201e4162888f10be146428b8f17279a46b43b686d10bf2432c9e151ada35a25d29e6c4cb26e210345888d1f012e02648c9885f1e2e011428c9255058a010c32784ad18de2cb436993cd0ec621dc865d0cb0dfa1e1410c925700414f3668f809723260264021804518de2cb436984ad0eda1f646ae8020a55710349b8843b189e193c9e5887518224aaa9e5c76f082a195a9e4c325159a025a9e2c015277d4ef60228b709cff01043044e539ca60052206c85f278a132c9b88e7f23264f1c9de801d002a43842d2938317ee10329dec69709964dc473f9193279210ec9e584c527794f2e4478657030601dc03a91b924214f269e2937123262b8478b84cb26e239fc8c993c515c2006400a8a21008a31bc59686d3095a4f1c43a88732726103428c84c90bf24f0e00c80150dfa1be43c280210e6e254c11490270206423403d440d881a4f0c26653c78c9e194c447938317ed4f1626593711cfe0c949e08acd081a025c28c850f0bf203245a74e7f989e39fc9e08c370c9e326c2d291bf278701e49064c37989e30da9e0c3251dca48329dfcbb912e94ef64358974a77700542ce91baa7732c449d6864e9a530d9c69453b786c24d4a967c86b15124b3c56051999502466452153b58ffa28929d9d3b3150d3f767ee8a66a76700cc52852cf95762afc9678a66a7632ae45608ce11579392e72589829d373a6c54a53af95061de45425389800a2a229bec6970d524df29b8d37109964c1c0c093ad0c9e217c8c9843b095a4d3c2338adf00324e229d6cd17094202629b8c85f26e14eae8d585f9243203ec9d4d2cd0c194e9e1b0839ea74b41a452b51a5a34a297a9d1c3d507114e4653c83d514cd4df643592aca6e34e449be843b095a4d3c9b853a187de0e729cfd12d14c14e763bd9096a7372ae49ccc7c315654e463559390a72f2a0c63d8a84a72b0fcc1ce53938a2e15c42e25391a6fa4dc698381d12706193c2b584a126e14df642f937ca71f1aa400c538d84720be29c2cabb0daa4cea9bed37d09964e129c5c01500414e169c58c4f087612b49c2538b989e39fc2568adf003200549c4cf17037306e44b85385a69e193a61bc6570032005461b84d0a6fb217c627864f26fa117434b9384a70f08641515385895a4dae21d936aa707032c9b052a38c1a033c95153819a864dfe58e8e9f0df14df618b832526ee12b441a843b10e64d3a58ecab9163a2af29bdce9f10994de6548861915394dde28b857109a54dce2b8883495e3143c24f84ce8997132c8c9801726e62bc29bac23305f12bc6578885f0996345c32786972326005c233843b095a4d32578c4cb23262bc400b536d9d3e4db2578caf126e71bb49b24af181362bc400f801b260e060c9b0807726e32fdc266536f858e085a9b3c46708d2005a578caf1099612b462793670c9d4db655c877715794d9e0ec801708ce217c9b3536b90d64da655d8c7b157d4d9e21d8c73269d4d96192831d0ed92bc600f84d1189e01dc578535d8c2a2a8a578caf11cff07640e8865495e3006c73f44cb95e2132c9ae8519013a006c87093610bf14d1e1848a8714864d1c541536386d64d4c081823300f54d860d28182a6bf0014543535d813a2bc400f801b099a01dc0c190e0a6b708c410b4bf78a3217e2328c34f17ed083e397820f1089132e00f86510a76166c2ce933d09954d6654e86db15354d5e3d893558db63412328caf10d5219429a9c3e30735194604e801f003619440c1807709964d4628c850f0c0d4d3e34b934d90d64d0a9a5cd43267f1bf470c8a6104522932578c85f15e2167463984ad267e4d268ef9342a68b0fc486f4af195e2193c29d9344a68f1dec8895345803e)) (q (ReplayFast.packedGroup 6 0x1aa401891db288a511a018c0150061511e34b82bf0eda1ebc4339055a0aa4d3a018cf17165a005c01892aca3b7511403d80f90352476aa22c6ed2861476ea22801723b5511604b942f0632121aa08cc352821510e00a8f17165a005c0108785240951064fc82d327f24e7c9a88738a87f0fd40ae543d81361ffa9efc9f905a64fe49cf93df0e7150ee69f9439950a31c4531543782fa0252a09c341042608bc17c52e386da4b8a9cfc7351cae1b949cf888f099a502c3b5921300ee1fb40e99400a7f30b4c4fc873f0e761464287939f0dca395c3038b5f0d5a3fbc94f876d0e5e0afc62d539f8dca395c61a84d1189e01e43b889d50592484296ed39f15053a963558c369abb1fd4131872e986f2204a1a864e85a727e420684ad1aba30dc16984ad25ba4fe498394370d2e074c28c85f1099a1ce403b8ff91b52504c7529342a83f08d41cd52cfa17a29d2752d32327423a949675403873a0a6c1d053f58d2e4da4895d34910cd0b4e25682d3186f196c2bb84cd0e6a4fd2169d2dd095a4fe461b85190bfe500c26687390fea098c03c8c8505a644aa96ed36d095a133c39a8d430df135764fc840d095a1cfc28c850f25ba507ca1b85f3246650e4002935f15062a1436a8d5ca8734d0ca1c86070c1a376c34b8129269950e61b28233074150de9fc9307284217e2a1ac59f1a2d507e39d84ad186a134462780770c9e195c4ea86971ff236a4a099416a5bb27e49ef873e986f4fe498385f90d624e0a4fccc3325ba103425689f9186e15dc61d8c350be648cc83d84cd266e0d143989423283e50d440e8487185a07343045435a84650ac7d1809506ce049c06a541f986a48cc1a292dd081a507c40e9433890e120c1f88ae8a83f15dc2668c35246617cc7d1941f0c8e4d42a0fcee50ede3b04920c9b5074130de4fc92dd095a30dc4ea8543189e223c99b85190e6249044108767284617e408180fb00f64dd404a5241a5ba30dc4ea888f0e6214642a19337189e27e425685f92846040c07d941e986f27e496e840d095a30dc99b87370e660d1c03b80790ad6133ca058657284e1a5c0b18eab019e17e400d92410c2248443b786d1239a0abc62d82cf05f618a402a86fd043200a415183cf07de36ec84d943310d65054a1a89cf14f6295c5408a6920762f844e6902b164150d66be840f084e2952a19ca891582299c213840e986f27e496e94330f5e1f743ed92ad186e2e749e35433a5ba50942878519282217e4a138549285e50c630680c91bb550be37682c90ed950b637682c30ee150ae0b9817d283f507c03d5423800a508aa14c60d108a04a43768040a84f193ca108656a84b223c39e87d719f5508e9d28b691501507e7d18094a1474e0c1d04dbb9b76428aa0ec3c7078a01041338feea81b110453652dda5ba501ca06941d0a32143ca03941f260e4094a10c1d32705507ea039410a83b4b7462684cea827211438a83cca73338649cc8866a5bb504c34b89f9081a12b496e85190a1e1cc439b941b0d2e5074a108d43268e507aa10c6a90d5a18343fc8fef1ee2376aa0fc86707c64692a0ec4ad268550462688c4f0cae01dc7fc860ca78b0f8c9e252dd8d2e12b444784cd099e4d0c03b92131d563fe40e980d3283a1ccc354940125ba5042a0ed4170e7a0f3438a8d872789506e9a19411a8223a9443554198c3e29eaa0bd343269b4d347529415950e110453b4ea5a81e11047525413a6a2502aa08ca8715662ae453b87c315b53a967528a82a81f29cc76b8ea0a81b193c9fc8c4ea817223c26685770c9d50261148a64a80f1a0461a5405867e20d2a01c6af0d624232a00c01503054fe632793c727ef027468b49f993f24f7e28c850f27e54f3e8a58a9c93f3223c266857713f14df61149328a6934d243dc87b3155d4d2655887c3156d104e2098e0586c64fe2238c31d062e0be2206c4711c0a4f3c206865b095a4d249be868110e94f3e25184a10ee24d9456684150cb207649e7537d881a15dc269851926ee4d2470284a3093e128423892ab26fa4fcc348845100321aa42d3537da7be181a9a4ce0509461284238840d269248cc9f88e05269213142069233094211c425692ab08aa4fdc39e83432466114421d8d4326fa196420a82f927ff086437e53fd8c3e29aa9fbc40d269211c470285ed2556128c00f85770e663704228826f27994fc61628770a69330cc9a48f92a7df169c00c534988e23814250849f26ee4fbc25184ad03b24d249b28acd0fb600629f7c46708d2006435787e50b4d381620693f127ee15dc7029337187611c425684cd0e6a48cc340865b27ea0b149f786ed1086320c6ed534f957e357456053378e6e1332702c471081a4fc4919845308a24cdc340865b095a1cec43a8e571c0a4d3a188c3111e2d4aae0ec92aaa69721141b8836f1bb54cde20693f10d0248cc2f98c3b08e215dc256907b099a1cc42288453089e0d149fe933726960b14702938ca7fb48cc1b18d6f268a0bbc20f864927f72f1c30453f986de08e29fbc45508e14fd66a18c3ca7e71aac30353f1986a10329f7d365058a1db43b885490ffd4fb60ea8fee8827104c17c53eb8b4a1ffa61dc5ed18754fa61cd83a306ce041a9f3c3d716154f964228e9506ce02528d6c01d0a9646b29efc1d90d52288400c83250e5d4ebe9ef93af10954f8e1b283671bb5) (q (ReplayFast.packedGroup 6 0x12844ea865702f21ccc206801f0472128c24f833900f615c46e091750fc620d418a872ea2eb007c00c8e1f84de524a19cc4a31b9e0ce426782f89b9f006432682ed08320da40519492981b06e4250865713aa05e42068c0d06c6373c261807b08320af4176864d0031373e1b1840d0e7a1aa400c833d099e1062606c1b90942128c11e84ad181a1cdca464c0d837212844ea84a3047a1a5c256873d26861aa400c9393067a3032326c5970b4a20d2267c2bd063e4dcc03d423d93aa45d44fc8018837308f40dc840d05a6490ca4b8dcf095a1934267885f23765222326c23d037210341699243292e373c25691750c9a46eca3f876b10de2174a44464da48608f40dc840d05a6525c6e784ad0c9a217c20d83712911373e639864d1869133e421864d1b9d06e6a4b8697248608f416981b9081a12b468e84cf266e01dc03c85530ad646ec4ea885f12da010c020809712b226ec04c829f0da61be43c88e1f10860f344de93bb0d5625d29ddc34d128a246401a8be11a7640ac91fcb211c9e31d270fd48129064c6a68ec36f1c3d133ea4b924305a606e420684ad099e1b444218419083612a43b48181247e34744b644cf847a525c92182d30372103425684cf27765262267c697095a133c326841b06e2526261ac36f18694eee3588371030243749dd549992da25641dc8952a92f0b4c9219255058a2c44206841906de525602294918082183a9d5ca4b0f862932921c2d3248609044ea93ab06de1034a48524385a64eac1b7840d248552366a1933f28121bf2a43c25d078a0a6c10b54058fce221ca025243a48651029e7d3cf10cd51261a6881aa883193c329856b02f201ea9d5c23d05a64ee434b8241237625644b886ab1afe25d214fc04100860f3c1ea83cb137908f6169840d047a395c00993ab053e0dbc1668017284b05fc21053ab8e621ccca12429f90be08f414f82d30dca510439a888f281646ec3b586972755510611e829f05a61b940dc84ad28921a5ca208371108951265889448a88300844ba899910cd133e8dd93ab0ed50a7e20687e91c2d08f6169829f0e62502c44789d503721ccc8dd84cf099a01e411e94869d9f4ca4750877b28113a965308a4d14e608a44d644cf895a4df214fc2d3081a12b4267930703023a94767948d0e6a217c9b6888b28820ca414f8482a8833a845488cb7156d0a7e14f9440a92716842d2872ea91b0dbc98381790e7e1324a464ecf895a3b3a267c2d3037212b426884cf189e01e439a91bb13aa193c11e8ecf290f1aa41b786e926de09a400b5477a0f229029bec96d12a64df44b8428f851e0c9aa04d40914a151264b689bb0042254c3c28f84a12f2944532909715714ed604b8099012a4ed29a7cabd0f662b0271cd477153d30d6166842083730b4c2068363186a06e42f992331c7235ba0dcc2d3186a0d8c20684ad037214642f8888f099a46ec03c934f1612524c04b8e3ea7ff0d8c9a2534f86c651246a193ff269e1cf2a24c36318e6256436986fd04320e829d5c7af10ce25d20dcc2d310be30d420684ad0bf2040c07d9449290e223c4ea93ab0e6650949a586e9012e06e29d5cc350bf2040c20682d310be512407d9487111e275439f928f2756524e1b1948f8dd22112a2ec88b28b9521e1b184ad099201ec20c8add05820b1415e817f037326ec04c81b8a89330d42fc80fb1bb60b4c61a84ad081a217c2fc810301f6521c2b5864f13aa1aa4a24548786c601ec20c82c1058a521aa46d24300f551261b1948e986b30d4a248519099d522e3388a9ca893134403c8077099e0b4c2068c4f2376217c1b194490e621cd4a46888b2916275420c82c70692120c24383f103d9522e4e0802119ae26eaa24c4d10aa60b4c42f84cf081a313c8dd8363095a522c39b94490c9e2754a48c6a9291f005c1638418a91b2bc49f954499382254c4ac8097006a25144dd8099012a1b4c30a867128921bf42e785d10a3a17ac0cd884ea9170b4c42f8c4f237612b4a448c732701522604b8099012a510aa43c9711c3226eaa42cd3b16994dbe9b78016a9071ebc43392aca9031f6498d547f8ed627e43ff4031812e026404a8030a8fb09b41e2547ba84e4c1c68b9479813a4e0aa3bc671157951d63388ab2a8e7195c4ea8da8a8e306b434a546f823e3fba8e2d1c5108951b66ab870e82870f140a183cca79f4f3c3e18ab322962a6a9e7d3cf157151ae50e8fef0795517e758945f150551a6542830914c5519e541830914c151960678040a3eb47d45315463950e19c453e5461a3822a12a2fcce1150951767a2829f090d516e07f85f8a2eb15248ba5459857e515e19b82f89e6f0d541eb8f36a3b7476c43354558082010c011545386c20f941cd5451837605baa27c81305ca2032a26c40f08160c1c15c544b8fb221f2a24c0171e2e4ccc4e0544780ea05dc04b82cea88b120ca20c48707ea3822a08cd17286a1abc43e54078dfa1be43c49299a53208b29fcc5e9033a17924f8ca25190a27c29efc0c900814e7e5398c7b14e90b4e169940710bd4d3e1f7839e93f31dac18f87708a1f0f541ef8a2a85a7510435689f905a64fe49cf873928824f7c445850ea3b73b943dc8a751afa2a12772ca811afa29c2287d39f0d5200c428c850f2822132434b840d095a476c2fc92330c8e0afc77287710f5e1b44433934ea3b7) (ReplayFast.packedGroup 6 0x25da4f2cc3313c953ae4338d81997e163464f8df119322d4c0e1830b217e02345678f8101d2245c037844b1fa633ca4f2c9e513d6287c5598ab914a24e6c532886723e609241258d81197d27966a1873d13ca53b45578a6129d62932a79c923098153c648e84c0a9d708a41ee85df22261e3c3c889a713c6285c27b8803267e1f347278f6f116a019c45891710d42240c49f88a7066216ec14386cd0c46013299fc86729d61c226c0cb530b1a070c6c08b8493cb350ca768a1713c6269c5578a61149a2a741ee911304521e443c7933f13ca4c962ef84b70c2a19c47278b05116a22c447b889505764c92a77c8670e123ff4434858d0386037a7b7c7cd1edd53b6a768a4b273a297aa76c7c310ce1a5ca4b54eb89aa53a634b94e78c4e181aa4bcc5f292e2cc2a72c4e300894abe9578a310c4a2a2aa71d2a7078d53861f08a36a9bf29ec30c8a7ca9bb2a043e18a82a9b703ec2fe54d9956e3cfc40654cf879e533c76d54d7950a2b6c53a54d5949a29cc6828aaea9a72c8481454d18cf619e463a4ac58c5a2b12a67c0fd0745144630785110c1553363fb85fca9971dd46365035a95248cc81a54c994b20f5453554c794b60f5453654c5809228f2a35c095012e0f8ca3554c39b0e2562a4fc103293d52ee0e094baa983109c1a78408a97f001454054bd87ba0f8451454bb836e04eaa5cca4307ae29a2a5bc00514ad52d645c841e881b195c3b0854b083a107c641843b06de1032a59c2f1083152c62bd864ea95f2a5465c8abca95b222c24554aba69221a2a54d2330ca5529e54a94a58ce22a2a9decfef277946fe8df8adea31f1abc8c754a38d524ab2641c371190552862a584ab0ed6168ca3f549fa46617f2a4ec6530c9e05e429f807aa9372ae458d8abca933196c58254978cb63162a46c1810835522634b912aa9074d246a84db78bfa36dc2fa548189c612aaa2ec3f124b9515e1b4918ca1ef1f7487b53f5984e183a408c0191fde20428bdc54922f54b7e22792dea79b196c919884f0d920b5c9e6433988a20ce2798c42d1e614fce52883e114754efe91e884ea73310b4427533d964223ec198421d843a4c961a88245040546fe2a28098a07f151400c4eab80f240fa348c6151d55133e56e841f063a0b42206c96d137a25644a983d726490cd600c817f0cb10b4e56d8a6c837306e42bb907b05a64efc0dc857720f60b4c99e84d2851f4fd40dc857709a6146483d93f327ea313c0dc857705a6515c34384d30a3241ec9b593f5189e06e42bb84d105a6515c32c8b0326ee46fc83d840d27e205fc267873b0d22169c00c8335051d133e9fa8c4f037215dc26882d328ae19640bf8b0309a64ddc83d840d0e6e216440e9399099d515e9fa82d31f25508e523824b14d9506e11a839ea82f1b6c38753fda7e20b14325841ca7eb06e42f682d30aee41ec30353ef8c3e2a429ccc2bd27dd39fe0228e7e84730b1468e8239269b0d1417c4c3b8b722a521edca4f157a2a145318a3904520f6c5a342d398761aac20681b90c924d3458182d327262c8c9cc84a3093e12b49fa869726d2517c43387af1fe53b3e18f8ecea79f44ac55f5139890e44e4241539998664d3661d81b90cb612b443a81b90aee4e6434a81ab1876192420684ad0d56134c3988737269a2b74a4653cd836a453a9e2ca7117c633e29cccc3b0372196c256868110ea4e640dc86810d0617b41698c3b0946127c34b8577081a12b49f986ad278a224ca0b4ed59daa0f5c9fe53c58d2e12b4a0b860d024621141e08ecb279a490ca115399881a06e4324923305a62c8c9c94c3b85a6128c0dc864713f24e4a169c1b9081a0b4c2bb84d10c9230ec91984212732106a210c36f058210829ccc3711bb54e4e35486ad00314e3e3388a6ca2b345647508f8514994dce20c831309050ce619f8486837306e425083390c9d490e1a383e909010ce642f83389d57187c54543398d5606e425086570672128c11e9427081a4dcc00e8eab034601d434b801f095a517411b93692486517c9c2c3e307454dce256840d03720ce425084a3047a195c00e8eab03464d3634b8f45269a1cc439b942307c6506a9a6cf4526e61ccc9a193c526994dce39e834709020fa4a0b5243a8d23384a3351758676120414a8326981b296c1148a468673217c3558338899f490c92b43398372128432b89d5067205e43548019081a133c03d84c30e7e0cec60644cfa2ea0af426792439c0a10628bac341181b222ca2244cf857a515a19cc1b90942128c11e89d50cae0ce426787330e6220b440e81790946127c00f840d181a0d8c20c924300f20b44767c31b0e5d303625184ad181a131c6e0917505f64e1434b8ee7108a0d2c5c58ecf14c2285c4f18ab915222a749bc8ea514e640ec3388be3229d303600f823900f6303417c44cf82f2133a99bc261064d133e20684ad099e4d0c1b18419095a490c26184c70e7a1a5c1488bfb03ba4e6455c93790ce21b22921cc0d00f5133e416881d081a12b426787370d520064147807b098e4d0c34b8291279e350c43391a50dfa1be41c2939b1b9f386442493790bd50a3e15e828f05f1133e00f873d0472130c2674c0d857a4e3a267c6a900f6006415e9256867306e425084a3047a195c0bc89d5081a3034399833906c6128c20c8dcf0626133a6e7c01f1b9e0b4219ccc0d0372))))) (q (q (q (ReplayFast.packedGroup 6 0x2eec538441383721a5c3138413103a20843ed87dd165a30b43054f6f8f2e150c2e184c90cfe15f26b1c9e51aae1a5c6b18799246652a43fb86d329de17f26b1c1b90e7a27946ab8d6314a2189c350869f13ee270c4c385e11a762b3c0468d79122e2d5c7b78a431f822bec73d82d700f53dbe36984f707f2104c3d791f310d21c2422594f71c770ea44204d6383721b4c39e89e51aae358c99f86d32a1a2dac4348e3b000a4d7ca848a572072393c3508f6e9c7721a43d7869726c248cc7d186270bf653a407d94e49ac71a5c20987af10d2341421d951106d2358c8c644138d2e54a411c9255068a0b147d1938c847348cc71d8239068a104a9b0c6531a3e536c2fe942b26c154a61b190671c7748cc16295290edd355e39e8d571c7630cc5598a9b1346277c50984f7100651d430a8ddd18da219c43584b30f1e1e4418795069c7730cc71d5019802a4062a95c5830e1154a6325841eaa171b243629171164224ec2dd84bf0ac21be271dcd570e7a13dc4018e3b130e270c4fb8a4714a218546ee85e118da34ec5f087912a0d38ee6ab95211aae279439e8e3b2a162a82a93c5e120723f04a92cbe11e4e21aaa85c99b13ae13dc40188670f5e1f342f0903910d610eca768a7d2a1601dc03c87970a864c6c63988430dd652344e0550b93ae266c43387cd0bc240e443594ed14fa10ec3e787af2a36296c68c8e4f0eea3dbca838bf10892188c1658a6d034228c2a76cfc11e4d468649d85ba9c771b4c6ab89e50e7a13dc40188670f5e1f343e794ef2a1a38ec8d085530f2e150c2e1857d0cb6185436486c522e22b928d0c86b08761b4ca7784f72a4a1aa43568f17234229949af8d1905961dd45f851a18d5a1aa478b833f0876546ca0a83e306c2547c7a38b8f0906014c300882b0a4538ee39e84f71aae21ac21d88670f5e279471d807700f2154c2a1931b10861bb4375865929da26eca4680cb26be4684a0a54ed8da62daca8688670f9a542a71dc73d09ee355c3698b6b2a1a219c3e787cd10d610ec4f287411006549430a952714ca4d7ca048d1916d21dd42b284b7047253b492a81b51c75549e21d951b282a0f8c1b08f451e8e2e3c0e48e0915d2194aa92c6d32a1a2daca924fb39e4e19ec7d955258bc2542ea8593beaa433c4430a8a0aaa370d8ca88c41b083205e4a884d579866355a6dec2d70f25355e34b873d09ee200c6ab8a1313be268c5258a9b156651d4636869f0d421854427878f0f2236f4a808fbd07ae0f845388fc314693ef67de886906020c2c1405501843e1bdc2f585e5033632826dec9df14262c84a808cf89aaf1cf427b88031aae261c4e189f7148e294434f86a10c2a19c42f08c6d1a761e445678b212a3a2bec49d8dbc9aaf1a5c4f2873d1006355c1eb83e12a46546c53b8fc31475546ea8b90392a4202ac053951aaa471a5c5368fc3146154862f086d32a1a2dac27b951d8d3e1a8430a867116423f4442795019276065ca11c5bb0d9d355ea8b86d32a1a2dac3a084f71006508c50f8aa10d3e1a8430a8d57159e2c846bc806100ca274411382e511462d5c37e82870502540425b804d047e092c7e994ed12ee29dc53280db06c20f8c2f383c90d7a043c09b5423aa3a40e42f095170da654345b5869709ee548434f86a1159e2c8457d88a311f624ec33b83310b76213c0cb86cf0c22188c0268a31050a3d74a115521a07213dc6ab551f87c60d8427384e3254e1fe4a0e4d57aa2e1b4ca868b6b0d3e1a84a7e8d571af1547605580a71416546e30a86710d9d5466425865b24a9545e12487cf23e554562b386f8aa270d8422791a308325446162807aaa1f1dd437d45e18f1e1784902550d807a00ec387550b8da653ec81c8b6b0452422437e8afb18ea22c425b89272a023c6c8af8894aa1327ec1ee9064a9cf2c0c92a51cb8a8615f2844c42f2395355e5ab950093cb1cf44018d4313ca355c526908929ce313455c8aaf10ce1f3c5f089a713c6285c27b903929de2b1451b86231bba541c8ebc67523ad541e0338afb127e2b3c2dd9505a2e21b32a77c4ad1a1e0a3aa73cd431866539a035c2ef00d5539e54e8ab9134e278c50b837529f64efe30a8c6d0ce2377481193bea113355c55789e51a861cf46198ab90d2e293484494e707ae0f845398f5f146d539e34b933f149a189ca778a7329ce4d4430584e30bea17ec09480410cfe4d8aa77c24b0e1e0ed426a810f0c114cfe432933ea1131a5c84483d707c229cc7e18a36a1132a7469d9039134e278c50b880329de2ed435094fd011a087c1228903211153be81c94eeaa03002c12284dd0e1d53ee25f878f0df153be54e89a713c6285c43294ee9aaf27946ab8a4b29f654044d189df14260dd47cb8e1918be32ac1138563033e540e44f890b10ce21ac3e48f27086153ee31894fb2a0330cc55954ff8372419aa7ec6a101bd53ee4d189df14263e5c70c8c5f19560b9c2b1819f00ce31d449c94f916621a8446d54f98b123b4a6abc9e50e7a1f0c6ab8867186627dc4c38a5129eb3e5c70c8c5f195632fc69d8b5305ce158c0cf90be9aaf350c27b8c3316a632fc5b587c323e6092c43394f5038616341258249007602346bc891716ae112ca7b8d57108153de2c6849909b953d64ff8a1f06c20f8c8f74d5786ba100c6ab8497165153b61ee8b2112ae1e4c030923906a6) (ReplayFast.packedGroup 6 0x37e14d8aef0f321dd406f869704721cdc13b8707246652a43279253834a3ffe44785fc8e0f062c3839491109644b4a314707a15a3ffca01884d109610a434f86a10ce219d454d89d71416521214dc7070372037c3a0869704721cdc13b880324060a6c4d789eb15662a545508a870da62d14a4882e91ffe0dd487cc34f04463d8c4208f1b0ace255c3c94fff95422a5455986d3168a1864a4882e9097a2a1c50f89eb135e1d0440186310d3e1a847ff8ef927f23da27ffc83f0ba243e40f881f323e621943e78411081222cc0c88ffea40748cca54864f0a86533214dc0df0e0e4a4434b829b2406196ca319253223246140d8869f1f8219c433a8a9b13ae282c4cd8a5b1a762c8481d8c74a407213c42582eb2a690a6e38380df0d2e08e414d920324a7194c327817724a5480e39b837528064a4434b869f0d42480c88c91850ca607440e38bfaa4074a447e0884f10960bac3c795312656480c8c2c6ed22f6461400b5519a7f222d2a01ca7b14fa518c5408dd32a32213a14dc23901be1c1c94886972a6e0d9ca01854300f606b414d93d8a8070d9c32c80cb28050a6e14d839ca523007c3759290aa6f037c32d884f04721cdc1ba884b2a3210ac3c782eb0d3e1a84a98823106ca4f64995c36504624caaa98c959006a251448c9484aa331e3c3488a7b14fa264c50184bd0bd6521e0cd923ca30b1f74a17470780ea0b5c0dc80df0d2e08e439b95312a322acc54a8a870da61a7c3508d2f2a6e29941a79487137602d4383812906da182c3078c2709ea1f6c8c285ef2a720352383ca87069e187c50f89eb135e29dca0a8adb07aa0ebc78187cf191e1c1c56a8acf09622bec2d98502aa732a1c0b1864b1ff21dbc75182af082210ec8e69414a90f1bb41618fa322f61ebc3ee88691e2e10eca0a92e3290d54de11a95371a5226ea697c6eb0a9612ac6978ea2aa6f08d41b280b0aa331a5c06f9531037208e4a8c84fb8ca613ec06585fc89f7347c1a180752a5a13eaa8cc69701be54c416b82390cb65464a9ac84f10961e3c34f86a12a6631c42158a5f13f6262c4e39484aa67264c52b89cf14063d145405519846a34a41a195190dd6152c8d68e91288a1962a98c0df0d2e08e439b8eab00ea194c327952f9ff24fd2a8cc2352a5a546227dc09509f554b611782c305f13d8e4d789eb15662a545508a650da6186425e8b450bca088c2e885cf112a3c6c056895b114617ac3c980e71ec554a6025850caa4f1bac2a589d8aa3300fc02194b587de0a8a06fc69704721cdc06f87750f322794a4887752a3152465598a951ba62a827b7c54318e5037e34b94ff0472037c4f282c51ede4d34641822f12b13dbe34b89e5058a3dbc34b89e51b7a0b1416b94ff190625b401a8919128a26eca46c69f263f1a842f08f459c9e521206fc2390e6e1a4406f8a8f15362acca3a84bd109e17942f580d70e9608641c28d6f14bd037e11c87370d2e3d14a5a80df24a9446633889c081bf1b4ca868b6b0d2e53fc98f82cd0596446434a85430cb206044b689c112de25144dd869f0d422d1469d903b0446037a88cc1ad02f219642a48c2729220dc4a46911900294c7e34b94ff263e1a542a1876f0fb61f7432c817f10214c7e32d818b02f234d420f8c830876210c1b7836922f643dc04a931ea96b08e439b86971e8a53fca5a9254a9ff1bac2a5917b21ee0cd2a5ac239068e1b4c11c87370d2e3d141f78291296a0b34a7f854317de25bc01f8043270e2d12a7fc36300f653a60d6839ca96b0d8c8ec84190a8610ec608876ea90305e432c51d986c6476403d4f458d223aac1a18dbd1a3e3d145478a9b156651d452f84bd0bca213c2f583850e953d1616286d31e893dbe376822f06de3e8c10b87af22c93d167a282909ec7012c2b0850c9e8b0be46418219045e2d144b74dbd86860b1411a82f89aaf0d8ca5a4cd582fe106a5fbc371291924fe0338afb127e2b3c2dd8cd493cb48cc92a441385864dd2206c6eb0a96520211cc73d13ca355c11c86810f2a53fa11cc73d13ca355c11c879915de48cc209800517ee10345404bf78e7a104c00292330eea1b4c2068a572226290a206c179138a1032209d233293e040c5fb423988261cf44f28d571ede06e46de8f45000a08e45404f459566268c4ef8a1303722b1451a862310ce1ebc6ee886b0876546c5408ee520460d841f1865b1e8a3b7476593609b7b200c39e89e51aae3dbc20981b91b7a29447b18005148608e643387af04713d8e4fb89c3130e13dc5628a270c4637742f08d3b17c2541c16b949f00f536f6401873d13ca355c7b78413037236f47b1518da2da295a7b1c005100613dca8488670f5e08e49d28a5726be0f74a8b86d32a1a2dac2f09039231a393c09788b51ec622c211cc23920cd36f60dc84f7158a1b4c3a08b6b2a1a545c5f0886b0876546ca748a1f150e505451d904306c20f8c9db862312863d1476e821903ba01ec5a18f951b7953a6435843b2a364634788933f8c4627ca8c6d0390bc22f84a938a2d0c463774a834f639206229c0268f629ac748cc1628bf088271cf44f28d571ede1a5c31384130f3248cca5487f70bf1104e39e89e51aae3dbc6b18a4b0c4e1a8434f8ab31346277c50981b908262a040028fc1158a39ec2fa8a3500f6196c1f082d710961e3c67c8f271f7a21a410c830d276e)) (q (ReplayFast.packedGroup 6 0x1c346a1881f1426277c4d18a8f155e2a043bd915d0b6632ac896842b2a05207e06f81930e1a350c5f085e116d65434433886b0f86537450b92e48e1b064c06f82390e6e12e41fc8d430c621c3450989df13462a3c557877b0c3e1bec6ee915d1c3216cc65588672a0612c44e687cb0f92088c478892f056e14d43aa470d8972350c433886b17c21ebc3e187cf0876285c4f189a715224fbc2d989cd164206c4224917114e61b341b483e90ff216a461f828f047e09840218bd3143a40fc9c98b0c8b671e4437d82e7109912e69cd8866851f0dac3864193851e037c433886b061e10ec0c984b90472187c1a3881f0b662acc5408ee516563f0481e83e91e9a33e47218bc08b673c44435843b10ce1ebc3698b6b2a1a2f84a77882b11d229945439415069e0fa47ce8a3b07be323c91c8f27097616cc8ab86f891d32f84369950d16d63c44433886b061e10ec13b85e125ca295c81d89cd2a6623a4224917114d21b341f48f9d145a0f7c6a2482ba5f617f4081942715de150c9b08ecb17f5207e788886710d60c3c91987990372207c4ef89a3279a2aca40fd2330f32219c3d78fa30d0621ac187843b0da62daca868d2f103e50544dd83e90ff1207e78893cc851f12e406f828f15661b4ca77857d10d610ec68e8bf7137515f62a58d2f02f21a0c32b428f903e064c25c80df04721cdc433886b0f5e10ec30f8957051e219c3d7886b0876255c68e8bf70afa2564375854b1a3e43bc9c9457d90d610ec5fb88670f5e255c68e830f0da62dac2f089430bea18a41a389970f2e150c909857d105651124cbd03b1a3a54441b485fd0a1e3bc432b854b277626f24abd2330f32358a4a1d50d1e2225b49e6854b21aa34ba40fc4b904721cdc3838943246601dc3cb8543051e27542be92fb03da207c9e58bfa851f0a3c44790d515dd250e38389428327037c11c8737152a255c6ab8a5914f62a3c50389d3132e1d045f081929aaf1cdc53d8a8f140e274c4cb903d17c221ac6be843b14d60fbc1b08d571f8253b433a902292af08e439b8a95151e12e406f880312ae29642f0903b1c9e265c5038c7513a62f84433886b0f9e10ec590844914d60da41f495071aaf3d1c746495d86d2113ca8849578e6e0d8c383923312861e5c2a18c7323763a3c4b74943a466546c8ec807b082a527c6ab828e89731d0406f82390e6e09dc40189430972255c3a084b90da625744d789eb152a2a84a488a8714ca2d1417490f892bb1d044ae8be11ec6275c505899b14fa296c0c9c34f084e1784638903d10d6410c79388f3033a064c1c6822328993d8e3698be10c3212f45a280290bc2315484d950d10d61e4498d8fb314ad25764cb89d3140e29ec5458a590bc240f484495248973284c4d18a8f15362acc52f861920764224433886b061e12e463a89610fa2161e2c785871b5912e68ae883b0971255e3a0873704ee200c36990bf135e27ac50f8a95154252445328619097a2d1411582231ec6159c3c9895712ba3c6ca8c50bf8da61cdc401869116d634eca868be12a4242fc14885e10da612f45a28c5505d24c6c9df50bfa17e2a2a98dd089044631d4867cf1b10823f561bf85e892871d0406f82390e6e200c7ea90cf13d6287c5598a951542524454386d317c22d14174886b2086250c6568792a19f3f5406f82390e6e433c50989df13462a3c54d8a810c3240f4433886b061e1114a3a914f109d433e7ea837501be08e439b86d317c21a442f08b6b2a1a21ac78890cf14fa4b9681e94eca19f17849df4fd584721cdc8678a9515421864a488ab30da62d141748a1f13d626bc3a080df10062f8443387cf195a1e4c4ab895d164222d48b88fd4a19f08e438380df219e219c43587af08763474a8d807726361bac5fb8958a19f037c11c90cf2a420a443698375168a00a42f0950d277d433e11c80df0e6e2a2c50389d30da6200c69d8be10d2242fea53950a9b7b03d49724aed897a2bb2650c5eb0bca03a465047078f3236f206fc0df1a8608e439b82770c621c1c4f58a1f15662ae454a939b193e32fc5a9830b0b1a324426b81c31af223cc4988b65192e07e41298441219e1dfc16d86fa8e0f1c1c06f90bf047148fe11a8bfea17f350c85f51e194c2109c54150bfa9de1cdc85f873723c22a0c81e8a1713c6269c5578a830bc234ec34f86a11f822d3285fc69723c2285c4f189a7155e178469d923f246652a4588864f293a05e40bf897100f614ec00b833d04b64fe4530903b217d4fe611885fd02020154a5a523fa3c2373c91f51e18d2e1deca4b90ad0f861f2450989df23c22a3a91fc2d7142e278c4d38aaf291a298285fc69f0d4248fa6e7c23501630d8c058470781be350c11c87371b9e1c1c4d789eb143e2acc55c8a9515422a1ca488c9f197e2d4c5a284bd193218643bf90be8e0f350ca7a87071a8653d4a7d83750d22500c34f86a11f822fcc6368beb142e278c55787912909373e06f8d4304721cdc6e789af13d6287c5598ab9152a2a84a488c9f197e2d4c5a284bd193218643bf94cc9b9f53d46e787078ce21c1a6e7d4f529f60fe41ba869117e619c46368beb142e2a4442784bd290e373a85fc30b03e2163485f93f9208553d654d8a9d1416266ca7a54cd861607c485f8c9127f33f4c9fc470798be213c5488a9d26f229845a284bd070a17aa14dc0990a9d) (q (ReplayFast.packedGroup 6 0x1b4c3dc869f0d420d348f982511af22d5c5eb8f45a9ee2102674d0bd14be29c434f86a11a7e19d433b903b1f9a33e2018ca6315622af46748ab10da62af44f389ab14361784a77903b1c9e44ac4358be11e4e103421d8031150933a64f389ab14361a7c35085e120763d12502c3ef140a33a48d391bb2407342c55951bb8c4e34fc32d85f90bea040c26484c500f64f8ca0f51a799d2342c5a3513d8c5642fe9779345098a4f8a674c4f7143626ac4f38abd15621b4c6748a390c4617846ee85b31a762f8449f4ce995621b4c4f389ab14360dd42f094ef277e4bbc54f4a0589ee33a485f8a0521f32acc3c2869f0d4234fc35d86750cee2054406884d06060b8c67c4a0587de0dd427b82770da61ee485e89af13d6287c51d869f0d4253bc7c78bd71bce08fc5028a7715b643e45438aa10c4e48fc91985f4940b0d8450250f98da638741288fe71af201845ab9407096e137285fca1b1356279c55e8ab114721b4c34f86a10c4617842d98d3b164224ec63a85bb0cee3322674c6970c5601442be9345168e1b4c315869709ee42fca778bd71fb633a285fcab11a762ac43698abd13ce26ac50d812f0bc253bc97784130b6654727cecab31562212c896907710d6196c5408d1f087600c21d6c43b047e043c1d6802314ed096e12d92d29edf21a4420830b03f6469a018cd1d17ee00c26e9c67510952d1e5588ab3128f2a6ca3a8d3e904306a41ce457d9c424f8a209ca9f217a2a8206fcc3301bd0a7e340906681bf0a7c34b80df156a1b4c4d98a231582104c39b8a970c3e53bc6e98aa30afa2a246ee882114ce109c1a78c71207632ac420865b139a234c4788a670c621aa435692ad05f6251c1e7939107be115c7ce8a3c928f0d3c2138b470712088c84380bd289a5144a604821868e1b4c1f7913d25de17f435486ad00aa040c76588211d661bec10c82a314422fea410c5fd02062bbc4a3457d956a1b4c5608a971ba62a8c4108a6707f22a5c56086d30c3e457434b89b3144618c435486ad255a0bec228857d1d662aec9a1903b0df612c44e6822311e224bc87c457d8afa2fdc68e897490431b4c1f7913d06c62ffc8f794db1dba08c44108aba9ba7187c33884bd168a213c2f5821901ae0e149898a669a5f02f407649478bfa536c3568103128d208669789748827037c5608ab50da61cf44108a891ba6104c5764dd395122a8c3388f6f109d208639e80df14a62b0414f8ab50da620846e98a672672444c3ba81b90afa1aa435690be9ba72ad436983631ba62bb6a77906690430fe414f80df156a1b4c551867129de317c55d882114ce0f74576482186c612a4410817903022bbc4a3cd2f230a25d2410c36309522b7422894a2853f30cc14f44fb9112217424581eb17b50ffe1a68934853f037c55a86d315820a7c544894707fe53bc4108a67225a31c43ba8eb30cb613ec901482181be2ad436983ff0e6e53bc4a3829f15820fbc89e85fd020646ec8f78821157546eea39952f0ca544f61f786d30cb61a0c9198c5f283e2aec697926687ff037c4a385d9053e2a245608ab50da61cf4529800509ee104ca7790390bfa040c4108ac11f8226cc5118eb315764d0c426884b0cea22c448f8c6709821d5424983ff108120865778820a1df18b48d5441381be001439e8ac1156a1b4c32d868324660d14a778c5f10962aec3ba8d2f2162104c4ba50b181f63e7e31385fa928f037c14f8a8915822ad43698aa30c2a19c4638884f14ce3dbc39b83ef128d3dbe5518fc1156a1b4ca7d89b3144610a463a8925109618544f7873d14a613dca8086fd096e2234122c2451ffa2f4c2c784dc911b3c6c4468af49c0b2ad468c8a5297df13545e9429f81be2ad43698bef14ce0a7c87793390e6e193c2968a9715822aec6f88eb307f21b4c4d98a23268612ec37d8223292e393c3aa87c721610a7e06f8ac10cb60a7c55192331f3e1e6416294ff19064d3489e8975045e381420f429f8cb6037c5f78a6707f22b0455a86d329de317c55d8aed2722113c4e28d1d034e0604697829e95db317c36994fb0c2a299c4f789b3144640ec5768a970e6e294c99d822926492fbe1fc80df15822ad436989b314460dd41b18bef1ba643bc7598abb109a1bec173934318be158c33b89809ba72ad4369865b0d0648cca778c5f157615f457782c5227a107a5f7c37507f2037c5608ab50da626cc5118aa317de43bc7598abb29f61bec62f8cab05ce19ec4c04bef81be2a8c5608eab17dd251e54b894716892fbe06f865b18be2aec55a86d329f60dd47b78737152e374c3c88bef22953dbe06f8ab514a640e432d8c5f15761b4ca7d8375109e2fbe1fc89b3144626040c58aef29fe062c03d856d1ede2fba8abc2c10466495a89ec64b030250b44ba4bef97de25d2410c64f0a86194c68f81b926c220843b385fd29b61fdc9ba8974a1f30adc3a887550f8a14d2877cb111a3e25d4166836f1a3a107c0e8817915de461285fd185255a25d41658c829f670dbc20f4f9f9d66212a7b1c1d91f3d358e18e841a9aaf0af420c4d458f422172586cff90c1d24d649a8840932f006c083495787de08d41514943897a426a474c8a52a5120ae420913d0df9037e61980de903f0fa4386c28f0ff2515225cc8c3125a53da11cc6fd0aca1e4a0c9c6810be9037e06f8193097208e439b80df0326) (ReplayFast.packedGroup 6 0x1ce427b873b0cb61a0458184b91562388c55744b9a69209dc4a5896d09720c144eb8a0b153a29f43bb834f18f62d545bb880d1a02124c821855d29e112e64fd89c717ae12e46f3494ba6922b941488f6f060b2dac838950d17ae379c7288a370c2a1ddc63d8b371afe2d4c5828cff096e0c144a54f6f943626ac4f38a39156e0f7ca754e5187be039c62e806f1fa641dc49394f695cb298c5728a60821b037c39d82770e7213dc0188091021a43e452f83ad10bd28361ef834f165641bc6479137103634241738fb4875b28d41ef89a313be284c32d868116062a6c16b83ad01ce317403785eb1fa63c6c25f88a518ea013c0f1813c897312e4433410d821a4c6a4b6ca1b1356279c5318a39153e2a141ef861d01ce0d3c42089350712173c2e882230456109444a8985116219bc2f54967858a2bcc4b342d39f62171c2cc876a821b00c458182d70d02196c36981b9012243e406f87390e7610341a0810d0c22147c72887b912ce219c6f3823f0f7241c45eb86d32a1a2dac27b82770b1a12e44b6821904460a8c1f48a0d05a629f2506ca0d20de53f2506ca6904a253f24b6cbd70b1a1ee48388de70da654345b584f716861bf43c3848f09ba249c496891d09822c14644824d10d2070c46144b98b1a295c350906f15b612e47b74967868254b4162829119060be44b3896d04320f7c5064e5194c62a7c5828e50821b00c434280df0e762c0c1a0952d0e7206e4206868121f20244343810d24ce1aa432486470d5a171ca3f88431bb6035400a860528b20a74291526780621a1406f873b16060d04a9687390372103434386810cb61b4c04890f91cfe02d47288c8324ce144c14e860926d6516409385491fdd4b4e30a8a30a3b3188c514511b94ae0f7c5164c83858a320a728ca1b13ce298c51c8a9f07be188c0738c5d107e24d42f58219130a0be464782c51509256618d820d04e9024606f873b0e7200c487c809114be2564557934915620fd47118c8d160621541a094830905388e7118c8d99ce33842968c8c9c472c0c572c34119be086470382f892b318ac1fa805112b21e6c571868703d605840af80ff034a2e8488d495980a206e4206885f07ea196c3408b0315360d0430a952d12b204740ae815f01ae032c0f485e7174220ec41f8b2d28b231a410c8a7107aa24d2048c0df0e760fd439c805115ca02443ba8e228123476457280df0e761ce40188051025e18ac42f87b90da609dc32d86810d0a2c0c16b92d30c2a41c4a868de7012216a42e388130d8a15fc17f8e50a5a71ee41488a9d14fa35fc56d9522a3b3037c39c862b15ca037c39d873900a24b4c3ba91d8a237171c32b8653189e446a969d2d32637217c0184ecd88f23b32969cae501be1cec39c803107ea014487c868516061e741a08de7012208fc7d885c7054616644bc876ea4cf2f5c04884d51f62171c2cb865926d636060c0809895cb037c39c862b01be1cec39c803121f22b9455b8a630da6360454f868129de17d26c0c9e71356286c3698d7f0d2e36047ae83d514e92b963158ae50da60fd402892670f362b8c0f58161034a53bc38484d50a462e842e352678372217c369868516060d048f98709047e1354151852312f23ec42e385990edd2b9631587cf0f9a1ebc53189e71356286c36983f500a213dc572885f0eea2b8c0c581eb02c2035c07f8a9f0c2a1bec1158fb9240a1a8425f950695cb279c50d84f70cb61a045818a9f0f3a3e8c30a81b915ca103408e802095cb05740af80d703ba17ac36486cf097e1a8457252578c5a17d291fc62b1179484e247806d18e947663dc880d0b52024636987b929de02428ddcae310bd1ffe2cf87fea1f300c406f87390e7602cc87c905510be377c1f791bb17fe0e6c1d1836728e60d9408393ad20cd46ee3ba91a79a86356287ccd4307de014487c885f1bbe469c85b945307360e8c1b3947306ca040440b8fb1189e15bc25287a70a460d044ab815304ea0c8424050f987de2c0c11a834112ae4edc1cd836504ea0c8418d848310aa0be2059c03101be1cec39c80b320aa217c3ba83ef21f2086411891bb0da21b4ca618f87081943e61cd83a306ca43e28ddd05510be469e3ba8d58a1f3217c3cd8ae30f3a43e407b94270a96205a87cc1791172476282ac3ef0d022c0c343823527d102ce1f7805120aa217c57180fd03d602ca82aceeb1606215411a834112ae51649db952d04e9316662c8ce69b7b171c2914bf9881a25d40c08bf71742114c22892ac806300c406f8abf15822ad4369873b0e722fe453387851366288c27b9055160208ac6324c6393b2279210bc6ed059a0dbc10b823f04ba29e49c88c63075d33a60c083711b793196426837b18c92fe655f8ac1156a1b4c4d98a2309ee0fbc66b930d04322ffc82a8a891f82141469f867511620e6c48f9267091a1302018c0df11161ce439d8ce9006128163118a3a875b188c51a4031940a00c41d69203217a1e1452f8867226e2fe44258e4f20761f041f4867527890eb627b90f90da61ee485e8a3b14ca1a7c35083df0c4647cc5eb8a1f13d609dc434830b075a35e44538b57009e1374a7b8139091e21047cec37f0df933a606f873b0e72222c502803119d2480c1fa90bd0f0a297c5fccf9d0d521ab44358b2d08762fe2674c62b09ee1a5c7ae8ce913d6287c5598a6514ee)))) (q (q (ReplayFast.packedGroup 6 0x8be1178e230e7609dc31888ab1a864db41678abd15662a1c55c8aa10f6228349918c990e9e1d44406880f0b023b4c1588305860a0cba167ce23115608bc167851f0f5e4db4425865b1c72316476648ab9c4608bc16787390e7600c461e87af0fe221c44a38ab31e2e1b4c8f9870929de4c9411f84d50cb62a8430a8a87143e27ac206921d0c1e4bfc90985430242025453b869514760d540c581ad07b2499c53288ab01ce397a4a3ce230e720b3c1178031187a1fc439d894724aa347c98d93258ca6073c288531b802a005c87391191095439e00a801721cd495632d87f10f5e14449a8840d1fde049c0e780950cb21bb43b392551095499e1f78231074549563c291f3287208fc1b2935a987b0b3c0188c3d22f6385a61ece23059e147a4a3c9471561147e39d851f006108be711822f1a861ce492a8abd15662ae43d88c5915722af49b685d909ee18c432d8c3d0e9e20347c7858118ce2cf476952559c4608bc16792670ff6026c92a52678062499c22f8880a4cf388c1179255a6da359c8b7451f8a3e2202117c2cf1c461ce439d822f0061484e1f492e3078945ee22e845f1e2d45d61a08480a2df4f1c576451f88ba117c23b8473003200545968a1d002e00fc01086d3270e4c32117c6270a224d44206851f1c2e1fc47f78127039e39fc32c94a9058608bc3ac932e8a3f11746468fee859f388c167936d013e027439c873b00621444273921d0c0e167c315851f110211dc22d847324422f1c00d865304ea196c151851b9096086499642cf9c4600c42a4851b059e52c43d68eab15c10b3e711854900621fbc04f87390ed61dbc37682cf0cb201d47fc85108a37152401887ef013e027439c873b15c2196434192331b524e0c0c1801b0682220422d847304ea0e748b782f70546147c28d85faa2df06e43b785fb12f2147c15151538fce117443e50f988d22fdc04a50e1838e068ca004fe78ada19627b7d027084e483a790c6530bfa07449c14c638a92318a728caef22f5388e01888870d5639447114efd98be3864655877b1f2e00ac2b1819f05ce106463a82af125e1d4477e875487571c3c1d588409d9b522c55c4e5181be14448c7916f0fce4fb2665d4010032332a711c6ab01be463c8b787e7191a204267bc46b10f1323635581d503a2196428893f489130fd42444c8388ce347404b4aed8ca64e0c2fe423d8dd6152c11e49678426211214ec075293d04161f98161053a0e8a06fc6ab10ed02ce22f86b110f9024608e80408063037c0488abf156a00c439d82770e7202cc55d896715461a0487c8aed1bbe320c63d84ad0bfa3bc408290e10cae00746e44c838c5a17d4256936895db024401880df0e7609dc55a80b312ce25fc5514967957e2aec3d8877713de26cc511861519be28349b4880f15ee12dc170832f03e223ec47e8af511c63dfc582822c8167024455a86d301be27bc51180310e7202cc53389670eea2b8c0c5868711562bb455148ab8da622aa506c7bd23e60bfc4074967806225fc04880b301be00c439d8aa30c2a28344b3885e95cb1e1c5728c7492cf299c51e83df1546039c03789ef1366288c32d8b0318ba17ac16b89671e3612fc5448c8f18e9283605980910062037c39c873b141a217a572c06f07163c6c37b85e8941b2afc55a8b0305ae0d04a96896d15123bac32d81b9141a2b949c84b558f7a20147908ace95cb0144206862b024633dc2038ecc941b299c5518615160a27bc4d98a231f0204343c38a0d04461bdc6504a0d94ce0d3c55189758da624d24b6c2c519062bcc4ba494b81c2261249bc787194122ae086835322a512e621182e119150c1649b8902821b1b4c5a189850df1024606f8631021a1dd418289df156202446a19349155e1be4406880f19ce3384434855d10fe41b476983ad92622682048d0f9060a297c0488a3501be2ac439d873909ee00c408683ad0eea340425c8a9b1156219c34b86530c4e2d52455c031060a037c086873b0e7213dc87c8091075a297c51a8ab10eea340425c8a9b15c61ebc31385f91de206a432990e10cae1a5c356876110d62cb421d917489731e7457183df1562268c4ef8a1301ce01bc5068a8102f2495434b89c514e20d3444c9001103634241738fe6860b037c39d873909ee00c487c8091021a0eb43ba82770c6225b49a484b912960c142ec8e23191a018c51b920517ae0f7c0f180e30c46123c09e84c1009e22ac4914305a6921b4c7118061101a0c1433986bb1afe2a724a5d34909721b4c4a58ae5260e14645aacef10bf125b606f873b0e7213dc01890f9021a1dd413b8ae303162d544b68e238f722dac5a1920520e220344658bd7045616c4909496d81be1ce439d8277006243e4048810d0eea2b8c0c58b550da613dc1d694ef240a419c3ba8a390df608ac1ef89e71356286c571818b108e2a7c4b684bf130a0fe445a90a9121a10da5aac6d314c63f944fd898b0df6203c7c78de705c233fc94c43ad8eea09dc318865b0d022c0c16b879d1a860c141d68a5e860b4d245aa894b060a28c44eb8a0b13362a7414883df14fa31ec6808b772086232c6478afa96ab4d2453189fb14c2476452d80ad1932339c4078bd722562d4c89b8ed320da24c4648410d8062043442f4ae5a0ce252e9a48f6f153d12e65318c8d14c1043606f810d2692350c04890f90062) (ReplayFast.packedGroup 6 0x7400f83731d1d567644791b70ee5566e3578bcca2c71fb48b15599aad61294ab65279a4f20e72acbc7ed0ee556565428bbb14e9564e32c864f034e4cea134c6e906de005c9b387f504d1564623391fc89df1fcc2778724ab1f02541b8841a9883310400b558d8aee134aac5c5a10b4a1c92ac4caa3157e2aec63e8a96ab0f24e47695425a84a2a7aac2c2291489560e16287990ed935ae0c08d6b162156062cf859b19a53f9e27784aa9ad73f9c6b54b2faada28845978726aaff0c943fe557d8f66339aabdc043008a1caaabcc64f0ca605fcab684a5008955beab78ab695af13bc56b55778032005ca4a55758dce1ba4a4a5573813e027481f864eaae31cac39283230ff94b1e96389f0a42f139490b54258f662a72134c72704d20834a129234a7fb2c0c3438ae327f9539ea73879d10bd55be3098a90aadb1cac7618724aad7167c2cd8724aad3166c2905567aa0628eaab2cab1156e558e36d8750aac30bdc11d555f95022a2454290bd150d557602a82acaa0728d485e8a38a59f29e49678a70986b540c0bf8bf7186a0252a81c09b013a540aaadc45510f555661148934aaaf1e1455f50d994be299c86c8a64aaab0cfc22b8482aaa701dc03a87acaaa30c8c3b9535ba6b62a6aaa7c9a713c6285c5a6554d94ca29dc1a68a6514ee28ec1e9c3d31a11552e04d817f05a21072aa4c33d04c20aaaaa3cab30da62d12aa2c8430799358e6b1841eaa871a1c5ed4e45869a3912aa0c77b14c154fe0958feeaa7b213c426877b1d9954ee19e82aaaa6f08eca3a55298c0e182ca9484e72a6d54e629485270ae2171aa9bcbc7213b196484e8652aa6b149c2518f069f130da42308f88aa675034531553194e61ddc53a552f956a2afc54b94f1157554a6303860b094a2f1c32c55258c0e309c3274c1582463052a91c57909a539c654d829114b62a7c5508e71148d547625b8db4aa370d6444a531986c61bb4166951b26321f6c00b817f083d546e3ee82cb26311ac6641801726ce1ac2209c4131535546618d82a4aa2b01ec0bc84ce98d7287400c8fef2212515c6355507914631d40268225050d43e63398cf183c61b224f0ccf113c1437623486b09907320c1b8818121b91ac60bf8c3501361ac487c95038a960cd2641c7f10596320c375854b0ee52b7e35791730a921fbc56f86591d564f2c20a876eaa033aac9e554ff90d610ec68e54818a92520472854fd95462b047598c6ca59f4b3c53b441388262a8aa7cd01b1bc553d66738c990a69375641b8dd510613cf622e8f3ca9df005400c94eea9e31ec45f6496f802a006400b896ea9df005c4e054ed8f622a72a75cb050219533e00e801f06e553362ba85c6943303a450c513f9df2530c89f8afaa9871e241158b4298cb00a463248ad8f9622b23c5c5050f1550fe028943e9b9718646e553db86c24f6a6f0c46b1bc146be31291aea5f30fcc97c52598b9a49629dfc803277d33be1b68ceea96b1fa406f86e500222f3c43b86b5144a0c743b993650ade2884904872ea0473c448114ae58f122b925bdc59116f524fe788893ea29f3c448a74f2b8f923caa0c6d0ad03193e968388fa4a0c3189483054438032510aa1fc62d287d37a68568de89b7b00fc6de538787c64e1a99ec0a926794dce2289372899f0d8c2674de18fea3782107c6e9041d4a1e7f792869cf31acc73c4e8380ea3a0a866c363219900ce1ba8032849b1b7c12650e78032439aa58d4cf1dcd51ae04c946aa8f717cca3d536f86de4dba744c4e71d114c3e36d930ea42f007c90b521d8d56487275fc26d1d7d255e1a08956a77f1c0c9df421d8dbe0872a23c179288d4d063d09340a35b46b468f4cd38dd2334a3d4c57b0f5141761ee905ca3470d848d14baf88f22eba763c26d1d8d3ae63768eb89a8b22246a25153910e454a2abc55729f1481e04f92069da7155c769520186c64802a54cafb18ea2b3c1268af49d930fd4764408fa472043411187871f6a31d43dd808f15e909363de824d0e15528e3e382511745527e05c944ca93b350c42054918ade1e9aa46cabf2692535aa43c8391cb21712a3ac2ad05520cec13a547384320e8aa1ec7af102550b64fc89b50ee1507606581a5020d506e1a5883f162f2c5c1ce540d8eee2982690cd21280f007428f8658a8072c0c17b8858a7f323f419753f5a8d22afa9f7c32104e94fb655e87b915814f3604e943ca79715ec3d653c7812a026404b8ccaa78b536c1b380fb283648ca6dec045013236f29dfd3490f622aea9c5c01727154eee25e8a96a70f0d84953941ca6d74dac3055375a81a29f29b5c607184e486a9b0d1a514cd4d6e54e87c315453bce1aa8ef2a69b21dc43d8ead1e71486e327921b0cb14c9668f94370ca5252e074894a8a3f167c2a745118d022bb2117ce230e7208bc018851f1c464c9439c822f269a194c2888ff91bbe217a9a6c22f00624d3442a80dea69b08bc5a58030a68711ac440533b813a00742a281830cb1147e442851ea673049c7f75325845e00c4775c8851dd54c6e2b19514a4ab1b4c52f521f9606484e11a94529ac3027404d87fa819f033c6b086590ada194a756c5a3243d3236755865298b31b6c7564c3d8a9227624a3c45b1101147e28f887a915715244f6422f845e388c39c803110f621dc28fc325191a1444597921f1fdd0b3e0e581d502bd)) (q (ReplayFast.packedGroup 6 0x146c32c852d05820c44340867f0cb60a6c373884506e6251c3d79097a6da212cadd451b86221a0435595bd05824db43d192330cb6425c00d817d002a0b543f98bcd110211dc28d50978622192c06f86ab05821a043d192330cb6417cae088451d364b8c1b994131ccf4db484b431181be1aac1884db79ac207444404cd587ea399a188d25720a10b066db8363228a1aac1888cd526da0b042f98d591add0b061b193b90582510266ac0df0622132426286ab0d02193c8e9854e862336dca05923319aa0c440c095b099ab0d8c160c2c118ed0c466db8363281648cc6ab8cd50cb64c9435580df23a600641884d5788ce355aa05d06701bd4c9614f80de9b7b00646de4cd588d233526dbd3251b6e1a049b6865b01be13dc2ec884b00db4db455c8abd15661ec44068c7b0b6216dca4d848f098201b448d53259b6e1a049b6865b10961aac6db868119521fcc3d7959126da2ae478b846902fe196420e852d055e1d4a6dbc6ab0c9e037c588865302f236dc96ed1d31a2d490642f8ddf0f4e36a48c7522b83c2402259ecc67167a3b4a43ac65b10e946b69b6874f25ba56ea84bc84b212d463e915885ea07f158c2ae86c49f471b5455c4e9b89ca12aa6c0c73b00a614923b1c6e70dd2025a288c73505490f6e7d1809f0a92564c04c876f1d8203ec92040df87b6144406f8e23207e1f643558e17235a360427a876303aa2dc26c0c7d915c215243419233243a2bbc2ca918e82e7347c32786530a8605cc577942a8ec740fc35587d90ec61a0c33f8aef0b8a221c41747639a3e502c57645118d564b1a1edc6ab207e037ca9283db1b024dac74a8629264a144474d809d225e1d8c32d923304ea54443d780551a7e29d436989571a0a293aa88c45f1c2d3a6e81f86ab01be4dac4088f5515c22e848b986830bde36a4239839c8a2340fc35580df1d2a14449b5862900aa3a6c04e912f0ec648cc53b827522f6255c70b8a510f5e341a74dd03f0d563a542888e9b1e2d4c9681f86ab01be3a542888ab115664c9404e8d5f225d4c9681f86ab01be3a545968e9b9eaa1524ac99173013211cc73745118d024c9428847638d5640fc4a3836113623a3c9f280950ec605f432c4d8187b65494355903f01be27941b180792a2211a440886af8fde152459c86ae87b75494355903f01be55e481a936b0c520f6c3d787ef102209a46c08e9aa87731c453d512f9a3e194c27a81cf16e1360681f80df0d564dac3148d8120a2196ca1d4e9b836229944d78a1f13d62a5455e8a8714760f7c6478e038b72513c89786d323e63e3c38482ff18ea136459043db81be55e4355936b0c5201543089035045e549481f89471c2e21dc22f847708e620445708ba10a92196c265921d0036135413a82ab07b634fc74d426995622a0455982691c0555e6a9286ab207e037c22a8c351a3a1abc4085525a07e51463f8845d1c2d144634085111a3e502a9c6c8851e1d103ea28840ea31f1dbc1768832a07f1aac06f903f0cb61a048c78deba6da212c5598a95157237ac55e518fa2a6221c43d918f08be204291ac46524690d0e1a1823505594b1e22a888710f548d61d2836922d2106c3f387e502fe31aa0aac8870ca621f43f290e10bfa17d47788155090940fe81f80df0d56193c61386532a4a183c31481cf1fde2f1c2cf8946a2df2c9c42f503f81be1aac3278c270ca6027c04d8d1708ba549430786291c2e2f1c18f82df15d940d64428f829b4704041d14c6386860ab417b883284d3297c2138ab281bf037c3558e3704d246b4a0595a084d31fa437286ab2b22318c58a928681bf09a43ef888701bd13be532911314a110860be909c84d309a4340936d0842196cadf4269884209a4355864f0ca6223c5769187039e55d45c3860b09e20114314851f00f221141b29034884309a46d186ab1c2e4e3421084ef28163c84288865b246a48ca210c6ab271a56f494342699b461aacac895ab2b5a40fc3f98d6b2aea09a432d92330d0245bc234817f0836108420e834b259a0bb4307872b021e072411f8481079e0ecc53a8a7718ae29ca8b7c7f315ae2cec96342698ca655e40bf8268a07f1aac6544da39b46196c340936d207e56fc34086ab2b7a1e8c919865b1c2e037c4a3845f08e611dc94384f30c1e181c31485ef188e083c1ce95c2a07f368c34086ab26da196cadf8ca89b471aac3278653111e40fcadc87171b4645baadcc6ab2b7140fe35586530c9e5644588817f207e525400b87f31951568671b8f21278b1fa471b86e5246630f4ade845f14494e3604e95a0a46b220443b87a32b7a117c239847715ae48d49e2938d20be0264374956aa71b006c737938ca78b1e8c9e2956b10861ba4a0f95c2a78b1e8c82f801b278a570e16a82f904324ebc996428b8682120414582f8ab831b9c3748094ab7f1ebc42594ae8a37146c17c55bd88ba47f2addcabd19ce2ae2adccf21110156dea6c86d50e9d56d644390feab67220c62555b181f6568a56bc6e715ae0062ad7c36f132156b6ac8940b111e0cd4277c6e709dd56aeac883a522d211941b487f319aa31aa8dfd56b0dd246fa69ec1e91a7956a669b8a90ab4f486c2a7909d00ee3fe2ad2c2630e59568e1b18d6f05de107aad0c88103a2427432c84a51d0d4e3616a938c9b03502c2f68d1e8d5f1abc3f7854918c619643758d80ab3f) (q (ReplayFast.packedGroup 6 0x7456243118c2a29f2133d191075d033e355854f0d56454c355809f08ce01b43d5809b2b7a3f6c28d87af1e723b0c06792e119de417c2968d1704ce19246a1936d2b6e360493e91ac84cf027cad38267012d033e3d586ab0a361ebc18887ab00da1aac233851b0f5e56f46388631013e34a404d89f11a862c8c38480cf09aa2dc2694c99b14162a6c5508a9d0ef240a44258c59101a2c6c4978675092e160429a4c7194fa2a1ca308a828f571aac3d58eeb18e1332e3098a58990729f43098a7a8f5736943d54c7188ce1aac8858aed910a4d324f0cc7d14f5119e23389e10fce385a4f0c4671c2e0c7c16f84671906278470b87af0d562bb4188c31115792bb64f086ab08ce01b46418aed1c2e026c3d78bf72b222c8e6a1936d0e12203426a85b9244252bca5390ca95db119c35589e100da56446418a9b1c2e1f9c4f849e18d562782562c4e3244127c65588ab323822aba16ac2d506c621ec4438e7093c3119c61747ab8fce388c44187ab062e20c4aa1885a92cb3ec497547ab8fce220c43e4649894a417a288c015002e4f4a265c89512c9023e369808e88430fbc19d82630a210b565058a9d26b23bf455041738e6a569206fcc55152502ce5818649164501b603680b30fb2037c1ed81730d0648cc577888705a905ce05986ab00da1f640b98d2915c2394c00b8d1f27790eee6dd83b114ee29546388a6885ab0d144184155827627ca059c06d2b66037c1ed86ab22a6221c05984c5099205543d5864f0cb21a0c91983451856108487084cb090d060e5748486816736f406f80b315da19fc34186ab00da0f6c4f881830fce39ba0c1c3610cfe1a0c03680df268622042368ccb0306278407d923707760e720c1c68326761704562867f2466417c0c193c705aa36a411985250bde4f5c02949f181be02cc56289f09b7b037c0598ac50d5636f40364aed81be1aac32792dd281502ce35580df00da0f6cad980b30992454c44381550f56193c32c868324660d146159401255621ea3d5c887286a345c2e08c2b105e0d143d5415580da221c8a984ad2b66115443e94110fca19640bf908c81671aac06f806d07b634a4712888701661f940aa86830cfe449c665415580da194c0aa81d115d902ce036888701be02cc5768683246619fc1a28c2b19953a9e2e08832884310846654e6f8fca332c3138ea693e31aac4f84e6785aa1962712c6ab258e01b26ded23513e136a62e095689a5301b4355915293e3037c31395288d5f18b485343db8e62388a1b9c7df0e621cb2133c46b04ce0dac1e6433d87da0144aa4422f93f641944fb4127867a4cda036c06d01be08bc26481270d561abc1b380fb271a0dcc4f88d292166005472987ef07b648ca694d45100d927c64f887ac8d5f037c1178127098a01b43578e9501291abe11781270d5634a403690350d5e36a425694429a5301b406f84c5099240d4357809b19061fc404b942f06ca1eb417b90a3074217cc32949f185ee34a2093c6ab13e201b406f91d30c4e182c093854f00290dce64183729b53037c264806d278a38dc37287e915c2464c690ca21165e41ec39749f180da1aac4f886af8d5e34824f8c0df045e1aac4f8806d206a36a486e86270c0e544426a82698f5e09a26d4c6ab01be08bc262806d1b52189c73f860b136204b26d4c6ab01be08bc262806d0c5a39fc2a7801693e3037c26484c500da4f1471b86e50fd22b848c98b2f20f627c261bc775240908be06f822f216208bc355806d01be189c2068e951cfd1ac65ea8ab2845f1aac61b80df045e474c31393390c150dce35790dd002908be06f822f06e509a65ea8268845f1aaca058c3700da4f1433f80df0c5a1ac469085c7045d348604e854920bd1ac603680df0d5e1ac486e8dbc986f01b42a7c7f10a37117444043738c4e4b6a117c22f01be18b42fd852b0282182a160c6d320762c046329204851b143c8cd8a2882fb3824240406d81be0dcc35582c100da05f4264854f095a4e020bec17d128e0d84a1a88450c9e1a0c28d417d81be13242a795bd0f4606e4a3d84c5186e1a0c2f6817d1f62192c68b925705aa48dc9d6852927a20a34137417d8cb234840be95c11d260252690c65901be417ca008da9003648dc9d0826e986f193c61b94351a2e21dc8df847310eb0d9c1ce454fa8f61a04329864f27ee490228dc9472b7a1fcc373871f213a569c1e681d128010dce1b9940b0cfe196c99282c100da0a74355851b0f5e3584690854f20bd146e43b888108e6117422f8e8519964cec04c86ef1b0d0e4e55c8abd18b22aca1b9d325058201b414e80df0d5656f41b9865b0cfe0e4c3d787f31996146c2a7c52d212d146e32c817d2b823a6c4228365278d0e4eade829d10ee220422f847315ae3a1473793c686e74c949b682c100da037c56286ab0c9e194ca6d8aed1e4217f42968e092b82220442287af0726120419495bb101e0c46a4b8ab680db01b4256831110ea0c4403684ad27021aac327806d1a2e166c18894350f4606e425687250da24dfa188c0df00da0b04a3d862720490b562cd84a5213901b616082d506221a0432d80df09ee17649d7806c85ab1aac28d86591f62037c18886812b7a0b043d1867f2466196c92b82d506e60074a03854f10ee22042cd8e6708ee4b5439a8e2505f1495e00f854f0a3e166c10743738d56) (ReplayFast.packedGroup 6 0x32c2210c6810c9e194c44781931b1618a40659051178e217c3ba94d926922f140d94417872602cc340864f0a5a55f21c9c0b30d0201b49b484ad20ce01b455d86810ca6362c0658193152e16e45f393bf156a18a4aba9051178e06ce749926e829706d40d983b081671a5c03693b10d2e01b405993cf02961a5c83b8d4300da2ad453c8abb2a5e2a8c9df8d050eee13dc3848cdf17ce16c45069369101e12dc170832f1bda13720a5c69700da4f3ca448ade8167105c0598a9f0c2a2adc0368abf14ea26ac4f38a1b0d2e517c435843b0d5a1aa4244814b1672298a0a5c8670f922f8c3e58acf0daa37c41a6882b1efe12f4a8540b3872601b435486ad0d2e02cc67089f108d2114459c40b3872601b435486ad0d2e338454e8a7313e211a453084510166108442f8a6107aa0bec2288615142e278c4d38775299a340428b8a37183e052c0878d73095a0efc3b19159128308fc5ad4517869a34240739001045643e47dc414b89d60f543158c1f0a42148c08781470e6a052c1df8a4d090208fc88983190a2d108617d8a17134e2a4479f95a9097a32b43398caf0e0220547c282e112510e4e03686a90d5a1a5c4f78a2314f22aec551935d255a337c36a821926d2326425684b712e213ac4a08a670842294c1c9885f0d0a171c5769155147a43e428e43939576337c113821f04321ddc5518a2313de26cca668aed147a43e463a88b11e360e4a576c4eb0c56307c1f8852302820e8a4a0cc9905f61ddc51189b31be241e45298735067605cc76487af147a203c87c8928882f105c34b86ad0d52122417d8ab70daa01b455f8a7513ce286c340863128be3ac44338be310be11443e4877516722b3c37d8ea114c623cc4988df10446146e769851a882f1a5c56f8eaf0d2e2b7c35486ad15da1a04a2f8ce11132217c234877508a2340459c84171282188c51b4b3986c62b7442281810ec52506228868110be1dd450b89e30bb21c0c3188a61069a105c51b9001159e35e4046894116ae240c59c8b5f1ae6441a59cca911e7e56a436688151ece078c19780650cf9105e228868119d218a45e28193269621142569307098a456420b94d90676098c8994aed87b20f54a2f8ce1146e4ffc5304adf8d2e01b455d86ad0d524ab417d8ade95c34bec51e4adf8eee1b540368a2313de26cc3408c7b0df612b48338193152e184431485b9097628f43668be7102a078c0f087b505c22d324f8d45f157525c69dd8aa28d570bd4243448980324e2a234c019002a005c4b843bb908e432a1c9cea12a3a3c9216ac841177e0eba14dc1e9091109a63f38cf6819f4a5c1fe408f82fe4272036c0cf0d56023c7568e1708b61aac04780cf1d5a21dc4438e1704d201b414d854915c23aac9e5920c85371aac04780cf1d5a21dc443806d04d24db416a921d0a5a0a6c5a3839321963b3462c8e388537023c06786ab1d5a21dc44382d5243a151429d860716e2043c70b8473087609a404e829b0c562f1c90c8c470ca6196c1ce83bb0a1e4ebc5324415954234fc54f429b8c0e2dc4036862f023a55d4973829b0e4a097c39f42d584d2023c35584e70b3613cc327865b1bd5033e0368269011e033c3558631082a30d42329169216a1f942cf85a30b32193c32c8b710c0e05e409186950c5e15dc8b487af06d2119416a8d8113e208fc611441584d2023c03684690fde15245d0917315be2ce40bc8181082a02645778af288d309a4047809d0d5601b4318846915da115470b8bf705aa1ebc3f2922118752bb604786ab0b4632a2234c08f08aa42d2134ceeb04d2023c3558b1f19de2bb2134c08f110a566a047c0cf0d562cec2348da521ba320c047812b17b204ac5b884d508da385c3ec82689ca712b42f5408f9906369423486ab019e2cec036845f1ca63bf40478e6f8c464b4a047c46900da36943558f93019e2cec86e8c8308be394c77e8f21081a385c3d78fdb03622d1c7378f2d007a135497f921d170e3604a4a8543021e073c329865b0d2a062c0d692671b763ce469f9071135e29dcaa68a6507aa42ac582808e9e7350e455e4f2d97aa2d1a790c06d0c5e4daa77ed0dd00da04846b58b71225e13d475593cb252139c612f91249b4b3bac2344d8d9b1a2ac26b5c1212281320e35580cf08d22cec22f8e36985f320c54244698d56033c59d8d6b1c2e21ec73884690d56033c59d8d6b185e36949498e170f5e30ec275921d170e14b40e786530cb6425a61dcc3b157a2fcc55b4c3ba6da536440691c11875399e5428a8728c634fa6b5c1d503a2399c5b84c2f8d5630ba59dc0152aed11a606786ab1ad611a470b887b19de2cec738c8870ff52cee35580cf1ad611a470b806d167605fc84e8653003e3aacaa5446988d24d9c00c949499df1aac6774b3b9fde2cec5b84c3d8a921b945998c3d1d22316c393478b8a0a53443c54e6f9336282c4eb8aa114fa53bc54f8fc1036247cc7c785050f0a2c0467f912d1f4a4a62591c7bd1645394e443944a9c4b08341374c35874a11948b98c3518d5388e9fe94e693e3350c38589f09b7b3b2410282749b5329d41ea8a628a2300642884da580da2a8454e86ab019e53bc22f88810f5e525a694c5a9106533be442955a98e30bbc1684b2384a247ca562c7b71e59278620188408f570cb4407464986aa3c922a7c9e11505146e15b875488cf))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x18545a789c09e9b222473049e58032005c00a886b0d2e52524a9c017003200544a991ad1e9a46fc4a28919006a2f8c4f286750cee2b3c0468afb12d21e4442682e705c62d0c65b8f970fa13d363e08d3b1e9946fe3e691371e9b2cb47a6848893cb2f8c00b8019002a254c8d68945123200d469f8c5f1096213c259848908d20bac3c78f4d165a34ec567914f15f61a5c34d8e4f1f822524813894d1b9e27928d6c015002e00644e09119097a213c2f285eb01ae1d2c10c83852626409a7a6c015002e00644a28919006a01147f78a1d16be52544b786971e9a21ac4338ddd0f5e1cb439787330da22f1480c877b1f2e32ac3e49113044e4b944c0519b9e9a37744e68fd120c22c828c9c015002e00644a28919006a270488c861510d62f8c2238ddd18da213c259931ca2e72a8c3388ac0a283048408e8c41008144ce39292f12ae944be30281d72ad94386ac5956d03ae183286ec0e50bcd3b7e1b08365188e4b3476f50cb955642ee6c58d3ea167485439550b1983e3f84090929ca14f035c08085e71545428e29887c50e9d42360368a6f15522a9c3ec915a86fb283c0368a22817717348a3884b0bca0bac0cd856518ea227c46480bb01d60df487a8840817702ec88a5077801202e492c90930b1214da82fca7900da29ba81aca711b1e29e2812cac10d362aaa064c39d019249e27d2d38f14ed3e4e76b8a769d673acc5604f3995561dec5534f2da28617a4790c4bd15293c1e1308c229dfb212c427855b032248f2775c69b14dd3b7e0eb86069d5f1a6c5084ded8c1a181c0eb8dec9b7b36f420d4ead950a2f5c5404e7fa83e01ea70bca7b14222a126f6d219025a17e400e8689099937ae3c391e69ba309945ad4dbd86e256ba569c4d709b22b4a678c66319e136965a1880f19fe0b8413c929895c3188c5704d8b95fe2aac32e8aa09ae70d3459f4d0189aa3b7a658cc5b2aa108ee15582a9068208ea145c05107ea32c41a3930b1d9228740f48d0105ee0bbc145862b059d3406028811b068e0fd49858ec904be08ea67bc843095532a60798816823718ac08d4af193763744010425b87ea01446de82aa8237046c1fa805102ba335407981e915e232a412d860909c639fa654caf1023649b2578caf1023601441fa815d0202035c6548ee10b42165c39b87351832148c25686b3082618542f485cd155a2aac55290bd155132a608d8cd503d201441fa815d01e6096ca72811b0c19096e118825b002d2bc608d8cd503d201441fa815d01e604046b9932b102e34042718af100f608d41a08ec927b61cd467b8c1919521ada680cd8b1a01368611a94749b17046c02883f502ba03cc0808d732656138c40b4d0182361822578c4c30a4e148c39b85bd09d353342b9885e823718ac89e811d024604846b9932b0082138c910862b023613a460c913d1ae62bc408e932b0082138c65481210246014435b8cf7813e165c13a852312ae130c03d4ca9910a35c459ac8590af61a3a578caf11952048408e811b09d230643158d73030a048c1fa80511a022cd419d83210546255c118807b0082130c2a084e319ee12aa59acfef08de139c1b1841f058a0b3403d804109862cd2680c45d1fde139c6c54ca995e218ac274811d0e6e0fd43d18d011951362e35986069a0318ac6b98123227a046c2748c1900a2007c2718cf71a02148c261807b046a255c23882749ae70fd407e8d1383d622f2680d377095615a42c9855099ef138c0908123023613a460c862b00a2128c23385230b2e3fbc22e86b695e313a4090811d0e6e18ac1fa805115e232a4271852319ee16f42b48fef09560cec375936d09021b4409f8d59260133de31583f519de22f40f58c3499df0fd407e813f19d132a69f1907f00812bc60908123023a046c31583f500a22bc409f81eb19523fbc61a84c3008208c412d4ca9813e32a400f84c304ea255c03d4ca9a7c648c261dc69723b52bc689e84e915e2048c090811d0e6e18ac1fa8051117a03f467484c327be08c412d8fef1876222c2424c3b8d66488260cc06d006113a6090862b09d230ec60c84e71fdd30663158c3b06763b24118811d09c61814a4a44e9823618ac1fa8051020203f409f8c1927be13a427185269833007c1188c19002e139c78344e9a7be130c03d83411951046e31583f500a21cd4658811b1fde13a461d852902021664a9a8bca82371cd41fa8051217618ac08d81d503d2025445e84e501fa14a4293857119d345d403d4cb184c60cec1554cad910e3012654cc83055612041e182749907027c04d833b055628842404c3b87ea014445e85290a4e07ac2b88c35a5ee01ea5fbc23104ba0aa25dfc86b0882399a4d2c3df06a626925b8c219285a1b4437e4aeb8176066c5754aed8b9a2ab256fc363073a2ffc08182f700f520ae0f882ff05c236823b1c8432791160610988431a261db42b787728a2f01b453f442194d244b452a43ad8d021a6c53f43938726294c55a86db277e34121c9d34915b62a049aa8a42836706cc0368ac1157a2ae43d98fa326da27ac3188ce717ce1604991875119c221a47698307075906ce05983930365105e0a0860883672adc0368abf0daa1a040d984ad195e3a820d9c6810c9e14b432981931b1618a40659051178e217c3ba874f269255d40d9439381661a041c984170842419c3ab84ad1a86) (ReplayFast.packedGroup 6 0x111c180870b137a0a0441d92df044a404c458867918b9244e4898d790896092c4a94c6b81424ab400b8019002a2dfc6128999128a00d47f78a1d0f9a1f3c6bc8449129325244de4c25a04e00b480c8019002e0054019894c96ff266405092ad005a406400c8017002a251401a843b28d6442412584470892254c6bc499981424ab400c8017002a251401a886910d62ed43e791f892a72f843e6858d0e21252622794570799214641f883b1a0a21949f34811971e0012265c0a1255a46fc0169019002e006400a8045128a246401a8fef169e3094a4a896f20261a5c02483e110ce21ac3e790052072466a050c7030032005c00a806d1e1602842e689c109963c5c57891eb1022188423444cb932221149c686ee8143006400b80150da6252478b88410142409c431802d2032246401a8fef10a23e5c5b48b0109962f644de44cb8da60f5c1258d0506b20d5c2ef8bd30b1e123c26587d290a3006400b80150da601b478589491e2e21040169019207246fc4a28919006a086410f88511382254c00c8015002e0284813834b00da4924910495398d62042428c667228653ec2f284b70dee2bac42849498032005c00a86d31292479c81349498032005c00a88169023006400b8015102226f40368f0b1fde2dbc5ec8f6e9023006400a8017129a46fc0368f0b0e0600b480c8045123200d47f783d704962eec21f843d169e2044739896f0d2e2dbc214914e9173116c91447298446218442045c98daa35ca288c019002e0054900841b030a01d471f403f892e14da018c019002e00540228a1d1ca900b63948019002e00542888031129a0dd490085c9005a4ab440b8f17117244241f7886b232610ec76e81ed090a2fec4454031805a4ab400a8019002e144440b8f17117244242e4901307b22f8c1f78945007e246401a8a1d06aa2b6c2208d7d0f5e37e48918b930d2e2c844a49287205200c45bf84888b9300b495691bf002a006400b8511102e3c5c45c910904ee046c4b785c9129a254c56d45c98a22046c4b780150032005c40b8f17237e4ffc8d645118032005c00a90270a220f5445c89bc8a23409c2e48511005a487495647298d2e2cea288c02d255a005c00c8015008a28743d7851108d21f0c3d98b2d09121ccc3964511805a4ab445c9109069a37e400c8015002e14444a49001008a251401f8919006a28744cc8489068e1ca46198b2d00623c5c3e682a71c9e2c8410c8387085a178463a4999805a4ab400b8019002a26622e4c8b90b92442245cc02d255a006400b80151ea651522e4c0170032005471189bb1172404c1fa90270a22252401692ad007e287484e8c1d220e2b6c4a684190836511c90a8b0305a201ec571823b18321cd40dc85c92395441e01692ad002e005400c901307ea441c84ec02d255a2f8c016843b255a0d3484e5123805a4ab400c8017002a00fc50e87cd0f7e2cb49858488a13b0ebc1d88019002e00544a2803510d221ac5da87af0d2e3c0c94380c1165a1c144204e23805a4ab47a9802d255a409c00c8017002a251401a945522120d348158e23129a3dbc84e8adb08820e2405c91229c4722e480983f50032005c00a803f143a106471182d1242b0d0417782a2a13b006400b8015129a3dbc6f14e238e82005c00c801528aa22e480983f5204e14444a4802d007e10641628845178a00c4a9b48b9a0260fd400a80170032409c2888949005a4ab4421834b213a515461c88b9221205e47118019002e00544dd8c33242a02cc59d5215a7fa46ea84ec02d255a3d4e21d89e491730d2c80983f5002a005c00c90270a22252401692ad28aa30e488488b91e2e388e727902b1676404c8df80170032005402280351fde1a5c433886b184a0c3c88c8dda9173107442188471866388c05993fd1172217a711c8431c464272288c02d255a46fc00c8017002a00d4318869b17261adc433843b061e5154884834d2056144480983f51ea626ec883cc1d133200827a9c69b0cc2393c6edc4b31aaa1b22288c34d237e40ac5c9869b10ce0c3c3d78017003200540228945123200d47f78f7519e2270430492870c4e2cb44b790a11a163d3c590848918ea313478b8661273100b67f78a1d005a01b47858017003200540228ddb165a31bc90a9233004214444dd8817204e028442085cd1ea62704883896f0b7248c2288c6610a2148c60368017003200548df8b3b0d2e48c43625233868e0dcc44387330fbe3752910c019002e00540508355204e2e544a64f53802e006400a80451fde173461289c09bb73d4c6ed896f1fde01b4785801700320054022922120262d3c4e08f75204e205c6568af0a4433fbc8f8c62b19a93d4e6ed896f1fde287401681dd00da3c2c8df8017003200540228fef24422d3c34b91f11381376e0368f0b237e005c00c8015008a3fbc6ed9013184a270432e8dc49bb713dc00c8017002a04bc7a9862f1bb53d4e0368019002e005459d86971ea6008450892318cb639cc6b889ba9ea701b47858b3b0d2e3fbc50e802d221246fc00c8017002a246401a83471ea611a4a518c4d1e2e19846fd884f0d920bac0f0914e9ea7221c0368f0b237e1f647878f170cc237ec36287751ea548765ce8b3aa42b005c00c8015008a287463786d508d1479e05088408e531ccc39451bfa37e187c4b751bf802e006400a80451fde)) (q (ReplayFast.packedGroup 6 0xfbc61a807b02020d0c02a84e51d361c94acc88191439068e04c82a906ce0d94421957b07de31340d18ddf0e2e1e9c61a82f70202089238bc56f132108963d38341055a0a9402a826309ca3a6c392956b0ffa01b42a841a387de15e46ef87a7186a0bdc08089b481330d841f787330e6a02642bc907b0e2e068c6ef8c35020217c46f641a3844a068a38bc7350af2133439987a321e635340d18719020201544ab40998e6a1ccc1b3836510862c3403c856f0af617f4080839500aa26443d1871719ee4f9404bc099012e005238bc7330f460fbc38d871705460cec87e499186ce0d94421899118374b342554b0d8e6a1ccc1b3836106c60d941f78c1b0f46377c3d38847132230d41a0810100aa255c38d871919ee30f469085510166415458686529a4302749b881ed090130f6421806d110a154475e887698371cd4399836706ca0fbc0d1810302022b8c03d80550682255c131871b008633dc2a38015143a222c22f8e371d96120250ec48b0396120a154c1a3072a0d940818ae3020203ec37283ef2af626d4154807b06820ab402a84e51d361d6439249b58af2131403d805518350aa6372916300f215bc87e84ab1d361c8c02a82a883471b940d19163136a489c1f7922527421eb43eb90fc936b068c1f792250dca2b8c3cd8d9b073a0e8c9338adf06ce26444da85fd098a127cace872b0fd60a2476181e713cb06bc0e8848083470fbc91289e5034630f49c68ae30f36366c9e183a3035e2b7c14c848103a211ba4f2c73307de48943f6826313ca4894372879b1b361cbc83d85fc83471ccc50e83ef002a1fac61e8ae3175e0e740d1926715ba0d9c4c885471d8130f639983ef244a27969e589e50f5928761f7922503ce2b8c61a93cb13cb15e42fe429d8dca1f5c5d089e5187a1dd43ca879715de2b0450e8a891bf644b44258aad14ce45cc1a38c0507de120c14e81e726e2348250ecc3d13ca1ccc3eb8347106e1e545608aef0eea1b946fd8aad02f228745608dfb155a31ac32d865698d7212c5604c3d8fae1ccc4f2882f0dca1dac50ecfe1205d27964448ac118d61dd43998ba10fae1b946498a1d0e4a097c6fd8aad1c462794a408c3c9c4737ec5568015259a359c8c34c6b8e660d1c61287d70dca20cc39285951fc21712612c7d70dca1e5c41985690ed52f1627884aa9753067c5724ba184ca1ccc50e47e38fc61f8400a4b7f89d635749744b2d94aa329451f4af197421524354864f034e1fac3728e5713b2394457193ca8c431b943f088871a2218842ce949324a22cca512d34727112876372909e93cb027ca49958b0e6609ba4e0c6b30d6a13ac4dec173002926ee17683489333128c00f80790af248424b7c3e71e8d16be1aa880d101e16bc6b493151f1a2b3a4a6c35706b222542998eec84ff09fc79a4949840a09ba4a2c223000e01bc1c3819b1e31246662d8772922704845af47478cc220ec42587470c79214635a86b30069205e01c803b077e272a3c0c867061e21aa288c3f5175111b62368014899753b454f4489897a28ba234c363083e133c03a807905e21a3c42f43738d1e463a112c10315c501162fa85f90af21fda018c363249a467200ccee12a71005e3bb8a90802b00c49568017002a0064112806d15e200b480c8017003200540228035165a287401892ad18de11a4112802120f2205c813422580624ab40368f0b002e006400a8045006a2cb450e91bf06e625bc10d89bb1106216c625865b1b8a270210dca1d00624ab400b8019002a011401a8b2d18de01b478591eb08d100c61128f17005a406410d8031273a11a21d5c67906031e0442540318062487210dc035165a086c1128f1707561ebc0169019006a2cb400b8019002a0c0421d88670d2e12243eb8021201e0fe44a2891921ce34fc426880d033e157c4c044898f5e11a4a4b85108757005400b801908760c0490083f9044a3c5c01a8b2d128a246451286d1178a1b9420c82d11956317c16b819f26362602180c02d2032006400b8015129a279421d80330882409ca3589bc8437086c434424987160e1c0cd82eb0b95089690e80150032005c40b8035165a00b40228a1d0f5e1cb401884690f661224398896f26fa12f462689c080631ebc01a80311659086e3d7886b0d2e4a1a050d03f0bc900d605092ad243a005c00c8015043626ec05092ad128a00d43dc84891866313478591771381086e05092ad005a406400c8017002a086c4a68c251e6e4e1c4de421b844a005c00c8015099627048df802d203202849568919006a086c435824907ae092c9f383b510a220f46da83ab091e4cca10dc017003200547f78a1d1292028495691bf005a40641808be110ce1f3c00c8017002a251401a8449159e092c1eb8d0b044a2d5c46784cb13822464489870f22aa266441f8fd30b9e0ecc26e81170092365c142821b267926668df802d2032005c00c80151382092c3878919006a21046da848f22321792489c9c1123200d441d883d0dbe1b741d98895016e44642f34301844a005c00c8015099627048df802d203202849568919006a21947fe824907ae092c4288d05107a1b741d98895016e19c42f342498032005c00a8fef143a2522112c0170032005426589c1005a406405092ad128a246401a8fef143a2dfc81383dd211230941fc899918d6219c0e189130492) (q (ReplayFast.packedGroup 6 0x1ac1935221a54a116439589e507864a0a8fccf75153d0bf648d892311e22c8457a806705fa1a742ea85548e3b210c38e91f8a43b193c4ea85ff242b1f8c396520b90860d9e1b28366a403122c24181cb15d147e637386e90129479e2788e8689134abc62e84890bc9472eab38a3c8fdf1fbc3f88014a20f441c5314e3f9c7e2a8a74bc6070c1a075c74b86b70b3a1daa8dfc25f16b50d9e1b08367259a4062780c5312495047e00a811f08b23c028d6caa50b9a2a6a8c9ca490b9a291a8c7c07900ea1a3c6a24ded8c0e18346f6918983ae48642fd5187a6ea2a8a891c09d0136200206ac0d50129447e0d38d350836084c168412595120d3c5334041824a0102576caed154544661b18d6f083e032c0d28030a21b280c4e7808ca20f296463e8a5aa1fb21ec22f80149d7f0d842fb81231bae3afa871ce8317b51fe651f83df144e0f5477387f921c6290c002888708b609a400781a0a1c728fc1ef8a271dce0f3c8b550b3a8fa0f1413582d098731dec52647f9947e0f7c51383d51dce0f3c85987f900da001487147f9947e42cc5278a4902463d1c3fc92e124c20dac61c8a43000a003c7808323268621e434b888514a2198469b8a4521e7138c873c62b1591438e52183691e8d42ce22d844f14a60c245214489891228c280cd0b30e493d961b290189ca71b2491586c482cf059c2054b35966a216a6cfcf551eca367c00a45259ca6149284fc0190c0d42761b28367012941eea0e839ca0330d8c1b39211094202521a4c48509160c5c1a4437186e20252203d019080e409e1f48de584ca1ccc6f2925b25763bea80cc73304ca1b9c278872aa0270fb4968500f827604f405b80ee9ffb1f6c3ee80149753138c564475d8c3a039c1ef87891ffa17a43ae883f17513ff607383df00de1bdc4d2838f033e43927f7c7bb2a5620327d9c6d30db209527b7cc89096a2bea7acc363083d3d4e3b6859f0ee1398e3f58e629e6f1db43b9856f0a993c662cd87729e2f3bc420d4edf87d22e92739c461223d39460cb8d549c7f19745564ac7958e496a6d2d4c30f123692711cab11a062a3a70fcddf10b1370e35a801481f303e404a43d3869a0f4a6a5c6a129a52c465888094904320840f64d21859a3eca677c7cf088621a2674c6dd1eb100d622f845d006932a60e481ae987b13142904c1b8c1a44bc3034b63947a1ecc51b4b2f9472187454f4b0d9c3e005250ec2f7046d2796ac5956c92331b943f4891918dd1c66a6b8abe8e2f4b34279801508a605ec56e41538d362a5a021c3ef02a603cc021809506ca41fa021c4f102a603cc04c811b01ee548c37283ef0e2e1fac38c872f04be010c2a3887599ee0e6a38bc0f70dca0fbc38b87250e5e098c1498b0d002a07a422f94ac8e330bdc11887ad012a15bc255471782a6026408d95230eb21fb400a86e507de1c5c1cd8cf727c91c5e3728a1c8687114c20c42998fd606263f6801482a70fbc07b9553186a15bc04c811b2a460fbc43a83ef24ce054c1ce415788a600520a9c9e5012903de1f780f705120d0c0a9879b15c61e740f580fd28ba0e8c93393c306c60d9c04a8719110a21540d781570902482c0e8846f0312152cacb415786760a6414b8717039e055a38cc48b090a0cec14c8297221a1c5a1a1c3ef068e22245ed8c05035613ea0a9c3ef01ee046c04c8719110a054c912839d24ce5244a918367068627969668cf682a7026407b811b01fa548c079932b012a1c6444283ef0512279496684ab0ade33a467781530c192c3613182931a7a00524f2c0f313ca0fbc50e8bff23124dc4966872f1032288250ec3951089279609192888e330fbc07b82890132279438c836104ca4a2494793c328a604fc77d8299091527960368d710af6377c347471981ee0fbc6ef871906c6216c2bd8c3500f60d04245848302a207a49b88a2112ad1c661f78b6307350a2642186e70dd232a41ce410783964dc459740f7813203dc1b0826525124a3c9e192a5012e04a493d81070e5e1fac95f8dde81ef026407b82890e6a18bc4f242898e3202641f7885b0af64a041d1839d24ce30d442192cd03561cac144848a81ef1c641f78367073a0e6c07b82f700f615ec42d49b5947a0f6453c471981320fbc38c87350c5e26d44f2801b003a0d9c1ce88450e2650c24f2c3ef13ca28741cd8231275128761b293a893cb0fbc09681d50392120414c8edf073526d61b09289025249ec422499d94ea0f6451c4719911222141f787191d0a2674421836106ce0d0c9669571013a562c6e1499d87de1dd41cd884504321b4437d49918c1e182c275862e8e331b944228ae310aa1c640d480f70dca458c444888507de1dd41b2836306c2267496687170e4a1ebc40c84810652264440794d69323203c55f481983b2352a38cc6e522c62b8c1f783a3073a499c1b18367133a4b3438b872b03ce0a244f247178dca0054acc90e28687210c1b28367276908965538cdf1551026604c81a30af215eca6d948f04490aa639983470549089604c81a30af215bc04a86e71835025e953928e812b025404b41a387de3b7473f409987de210c1b28367013255ec15481a3044a15e486b8c3502020e544da422583460264154836706ca210cabd83ef0f460d1c112856f0af63a6c2fe8101072a5572112c1a301320aa43d1834721ae0d9c1b288432af6) (ReplayFast.packedGroup 6 0x3f445e08131076500fe6e98a872076141c1ba89931406273c54086d30dfa4e9411482231ce200fc98f886a807f2a043698e71068e34ec426877520761d044c98a03139e3c340d8917126aa070c0dd8ffd1c9e22c463a8b65125e094c5e98d2910c200fc3224d2994fe306469486cc9e1b1b4c7388d3b20762e1470a92f09ce32f843e6910e9ba723a46268a7c8a0f23a453e8e71150a141c37c878f189a2a1a283ce71150a374c544850711d229f436986d515022a0c5d08a431f763e1454387750ace158442f83ad0d8939c66e98a890a0e0e9450189cf0f0e48147c286f91502290c3688e710f5e219c434880f1a72070c8368b849ba7141c4748a7d1ba62a143c392051f0a1be45408a430da23c34738c2650e5e3eac5e84dd380da29fc62691d5150d141e4748a7d0a0e20ec89286f88a0f0dd46dd884114d20f541ba8dbb11d229f44c989cf0da21b4c36c86d50dae2a0454191251f0a290c6e9806d1ce229fc7ec889511d6235c2834dd3a24a44345428c4d1ba62a1a892c78f0f0e2a1c6268a84a21b29a4544935506ea36ec1ea91170b6e01948864e718daa2a0c3698a810da23c34acf80b51ce2097c5428c6f0e4e3eae26a87351e9629ea283c507047e3ecc8928df91ad2203c542450780c60ebc1d9843b037e38dc0b686970a0d23a69ba8fab26ee23a453483d526563be44c98a03139e20ec2e68f1b29f61be453f8deb150e30cc542537781ce40c42f5883b263523a69ba8fab1326280c4e78a2d26ee17942f48567263603849028f850da223a45408a4314f6099439a810b07da4df677d83c4a6ef4dd47d583751326280c4e7883b26d61bf498d812314f64e942f580510c560fb480b537581d219cc2f54fab9326280c7d5822b1be21bf43808a830da21b4c3c893749f57264c50189cf18ea4ddc41d8fab21e94dde501899318ea273c37e8223219d4dd63c482eb15022a1496d89ad0fae290c0388a6891d301942b3855f1ede3e14474536b897a186441d86fd18aa08a411582231e36228c63a85670ac217ac28680e700954d9e52b8a691b764e8a85cc0e907aa0d3485c85eaa6b3088c37e535587aa0d34815534d8f9a2db29a3c733068e40bc41953438da62104580837b10994cee01a885110f54ce61d283d507b252e452b811b14593f2e37a8fcaa21b203440a87bf065e443448153378d2e1d5a999ce9501294cae11192d521814c9698d8ef68a2f1a7c34c851715114c762dc8cb9102a34e41818b209f531e241138fa8a6270d1c443930788b60fa42415301875a1a5c34d864f14fd4bfe06b80d4a5e31784a4252eb9c1e2a12973c6970c0a4f7443352e3a0221b2296fd17103c94b7635091710d913fa63508fe8817702ec8a1505d87ba41741c5838f21ca20f41759112a5b70f747c286fd26523da41759094a5af0d4c070838aa5ab20ec41f89349edf3f6437d86f904463dba969c6e70dd24f7a968c7b12ac54b360eb929ea58f16e455e52bfaa1a52a25bdcf8116f536960328da48727200c1c94bf980da2fe27f7c6d31fdd2bae0138aea92db01b44b652bb80da528287cc0fb285136de0e98db6801f0e9400749198fd22462851c6db21452fd630f8bf4982b0dac60a4e7382f6563a30bc61721f125be1b48e7286db0d844b741858fd233ea085d2d701f70dac085409581f602520bac175012905ee0bd8094825304a404a40f181e2025207ac0f5012903ce07980948303060404a40d381a60252066c0cd0129034606880948197032c04a410b86da025205ac0b50129007600e810a821300740c2401b80360422956c01b030904b600d812ca55729446cb8a94a53b28ec52891af15294a5e273862b0c1140c630e9030959701445655291955a2aa45528a8d250f1ee465c4ee39dc6181a6c3cd871d1e0252940c69b1549492e34d8a48a39f1a6c51950b38916492c2424d0d95824fb443442eda2c60bb256ccd0b0d3e41bc6a5417782ee02521b8d18710d50dbe1b7837085db00543f58ad880430bb4531802106960e6c10c883d239d00861a582ed14c60e6c10c839d108e20fc41e89e71356196c6868a8506aa0d741ad8a7521661a246cd8681268a03ec9b182d705e62aa40109201091a221444a8abf0df61bf44ad869b0aca471c3c950b3953e0d2c1768a63073a196c06b895c9a1b196c06b883f0062343454f4031835a366c34080fb05de00c24aec83f1a190bb61a5834f069a2a1453a844f138a10640b19281110a2afc4ae90b305da12047a38e08a167196c5818d9b15522a7c34d909292bb0d2c1a78a85069a29d49408885157e27140b1844f08320d4c1a8883f13ce26ac42f90b30e821e6c571895d1a3a0b2c0b881751552025400a869b091a15fc44a89330c8a141c29b50b385e21dd4157834d14ea0d2c85993492ac94a06227885b24f7498442c47a990b621640d6940305ee2b8c2bd87a90d1d49e6275862b1f4249be0598606a4db20ec42585db0df149862bd8485090606ac17a807a92331b944ec8918a4af03dc42c486d888e37e4436525190860f241089196a49b03f49e1524b862e49d2924c1011ae20fc442c92251b35490608093c2a46f043c1df523581fe1a0c2fc523382024f527b0c88f1a9a3dec3b543d1869a1b4c1e88f60a4630814139522b810e02243e8522988aa121208ec11d24f5306e2788c1aa44f)))) (q (q (ReplayFast.packedGroup 6 0x2d244338791233500fe74f8847007e13c407d83bd011e3acc94983a51bc239e2047c03f09e203ec1de808f02560f341328c390e361354391852501f604ac1e6823f078e0f3c74f87750cfa375c6e9467d8c4a012414290ed0a15023e04783bd007e13c407d84f309aa149474f8ec7002a0f341e282fb021e4b8c09183cf0e66374c61c8625009246bc285813b200a158443f867c811f0ef401f84f101f613cc26a85251d3e023c7638015079a0f1417d810f25c6048c1e787331ba630e43128049235e142c5da886b02761584a5d867d832a3eaa047c03f09e213cc423886b0d2e1d8c047867c8ec700fc27880fb077a04ac1e682651872149411f88631bae2e3c6e995411b2e001483443bda54a00fa038ccd302520f0c373872e807f1c8c66985251d3e211c01f810f024604a46e986e700e21cbc61c8ef5047e0ef41e180490c4a0a146fb813a8e8f1e047d5403f908e183c01f843b221a116c35488571d6500fe391860f0d2e211c5c79541160e20c479c803f002a1ad4759931f0ec60da41848a250e8e2a0a98fcb8f2a8214949608dd725864c7c61c403f8e46183c3068847171e550430885250d663acc01f92c1078e0f3461c83eb263f08fc6e982291b2d00fe421876301f60da475e84ad061200fa583c26d2a8a3fca391c8471d3e1f7c75987e302561ebc98f8d851e722e1c4348723160d4c7e09580fb09e22e1c6c28f388a4b443c74f873109d63344292812b263d14963ba8e9f27324e2c39884eb1f42014c6e98b5f0c1e183489286970c2219c45c786c52a8216a40738524a7331cc427588190fc61cb451088e90b8211dc419538b9d3e4e1e132810b270e04ac275881907994e1e13287e324e54e063bd878f13c6285c4d392e515054dfe74f83470eea20cc39b910f0cc21a6c30f8ddd0f021b248b88faaa6ef068ca3893a090631ab43548014900320c472c8800a6eb1dec557536788be4a4a98fc7e323ce04a2980c7e304360cfc41852e389e213cc0958c4102511b8e1ab86e2a54f08c415451d587da475208ec60d0c0e048408e89e4a28313c42799140a41f1f8c41951d582462b1c92d84f101f5456e1a388329f571dec3c8954e9deb3bd47d58c3922b60f5c7c9836d23aa3bd47d58c3907ae3e4c8ad843b08b63acc75f8856a3ab456c7d58c3907ae3e4c77a83cf0bee0db48b3820506c20e6a8e3c4c90bf546d63bd8791142e4bc4557515b9f5630e41ee9540a24b1dec54e510f8ef62a427d5ca511f560f745324fab94a23eac1eb8f92a21b115c22c8014a1170d84a715037a54e0db27d5cef51f562ae41b692a51d7e116c6938f391b1640947598aa10b9a471a7d5cef515722acc1b6843b08b62d4c7594ef5a7e630e41f08dd38ef628da6a3c34500f534a63599292929f221c3ef882f0b2e33d2474c7310b8220ba253c8870fbe129a283cd8b1cde0f3c28388e9129e34a455c8aa11556173434d91c69a53392c6c5884f06ea41342598f3905d627d434d85611bba48f47938d0f8882272a4a7cd8b1096392c4f58a1f282a29dc55c8aa115560fe422384490b9a40942598d79129a219c6a3863c91d3141c6c588e910962e4c55548e98a0e215e435867d8d363ce2283cd8b15823acc4254165a3460f8c2278ba515ba031e06381cf2559031ea3281cf021100fe33e803f150a31ec54185071326280c4e7869b1a1621ac3c0886715021ebc3df86e5018e059441d883f0df20dec40295051af105965428c7b1506264c50189cf21823bb429691b50df21b5c77a40c78f0221ac1a985d5018e02e40b287290e91031e2ea83530012191429b8939125e230c3a481bf018d0376094860a818f0374063474998ea37ac11587008cfb00fc54285071326280c4e78a7f00da2a2433e8a870f0a07f481b86f90e02213441d883d0db21b5c2178385116231d444a91370e521a8435d8b210f822032394c86b0f022c840dd87488cfb23a453e8a7f0d02217c01f8a8518f62a0c42388e914fa29fc0368a890a0e0dd44c98a03139e1dd45718d0f0e02062c41e86d90dae08ac45888b500ce227c44a890d129e237c21b867d0e520f7c88d83d525be4b8c53447298d0201b4544838920d642a406b8a2d25be215c364888f260100fe01f8a831d421dec6e98a86807f141c1ba89931406273c6e98a87207600fc544806d0fb2221c53f915b14d236ec70a88b106f61b4c54095b50c42497c907437b8e521bf201fcdd3150e40ec28388e914fa0dd44c98a03139e00fc21788b116ca2d5c6948a810da634ec37e8e7104324e94114822306f64bc41a3884126aa2184534825314fe0fa45e98c1909aa12641568d2709ba13dc02a4d299326374c543903b0a0e280c01f842f116a240c4588b6518ea200c1ba89cf0e0634a452193a507ba1bf48d4883d0db243d406c8fab1f7a422a7d5c9931406273c9aa91171fa13c362bb84cc9a53374c543903b0a0e264c501803f085e22c45b28afb18ea0dd44e78277174229a46dd83d526aa445c5678d2904463c3437c884909653c363818993140622c45b28255076631d44e790f502223f42694c3d50dfa46a487a8fb3016e0eca01fcdd3150e141c01f8f0d174234a470a8a689e1b0dd452193a507ba431c37e4d29a076264c50188b116ca2bec3818375139e09dc5d08a691b764d9c1ea89ad26aa445c1118acf04aa) (ReplayFast.packedGroup 6 0x126c4338ddd10d61ebc8da846f08764e048b88fe91f260da43668eb50b523064417883308320d1419f847b13d20b4224dc08f077a211c887861f04363acc69d877b0d5e285c01f8d432a1a300474f87750d361a8479c91b5183219dc0f18fc1109e1b3c0cd85a909361ebc419834718723bd4618449baa1a1c2443484fd17be2e1210dc3bd221e023c30f88470ef61abc3c8878f1d3e01b44438f3904361a5c34e955b0a4a3f0424d954f0fca21f421d845b1f260f641288bba843700fc03683bd221e187c75a884f1d3e221c3ba86c90d8a07742d4821b2ab6478424d8cad0fca1cf441746af811e00fc6a18847269a13642d68eb30e1201b42c88eb50d8919f627184c50d5d0cf63158051067a33f40f48f5d1dc200521dec08f007e350ca868847077a3acc047814f09ee30043c78e9f10061dec3c88a170cfa19b48b892f10cee065c427467d908e0ef4759808f029e00fc60086230c2a374c892913d2a82393c8da8b2b17c614948b68f928cdb34ec0a7866d0d424bc459086771276508a336cddd20ae1b321dece9f110e0ef4490849b9d3e221c047803510f50ef6423806d1e72198474f8887011e1a5c10d85a90b2e00d40b4833f1f35086e74f8775280a05a63598dc282cf19b4726408f807e4dd2042d10f0c32211c79c86671b8900fe047803f0c46185430f8dd3224a244c887403f908e3a7c04287df1d661ebc047803f1f2606c43c7884702ce3ce456d886710d2149434f843b088e1d8c7d58e4f2a81021604780851d3e1dd442383bd02d23acc036888726ce3ce441786970cc23cea0b4c84704363ce40478085093605a4229817f0836479c1b7449b811e02740428847007e3e4c74f87751dea0f641a38dd310660a2c81785c50ae6275210dc3bd108e00fc7c981678d3619846ee84b308dd023e33e821b0afe3a7c3f18775010a0ef442381671d66023c79c803f0f1e13cc607872d0dd209bc24d937e8cfb3a7c3f18775010a0ef442381671d66023c79c833f1066126e2d489f4877b3a7c31186150c3e374c892917f221d059e443894f2601023e42387751d3e02143f1806d1d66023c0b383bd068e4d1c419884700da3acc1de803f1f2614942208e9f0fc621ac34b816907b2374c89984f3228200542e2860b04c615cc90e4169908e00fc7c9852506aa11043818168877b211c01f8f930a4a0d5422087031dea05a688b872282cf00fc3ba8e9f010a01b40478525108e3e4c75984410fc613ac396823f02ce3bd45dd41678fc60d1c0b988330b82086a047c7751d3e021401f816708a2086c3f1808f106213cc60786590e5a1ba42c9915b04dd059e74f80850fc6479c047811586de106a047c7e323ce06043748c0f18810216423803f1f261c0c3c78e9f10061dd4399873118723bd433e8115010a01b40dc8eb302ce1d1c50b808f04362b5c2bf81691f560ef470a93812a8213cc24d408f8e8e285c0478847007e3e4c74f87310e6630e477a808500da3acc0b381150e061e3c40181b1077a110429287632a823a9421789b88e8f023c423803f1f263a7c398873318723bd4042806d1d66059c08a878f0e8e06c442b89b98d3e3eaa42bc84700da3acc70a95410ec614942208355085642023b1c17f15b91d1e423803f1f263a7c398873318723bd433e808500da3acc0b38775037204543c7821b15ae15fc0b48fab1c2a3f0427995410a4a126e1b1841b23664b140c0408f8ef6211c01f8f93010a01b47598e9f0e6630e477a87310cfa21ac224886702ce1c0c40189e3142e023c10d857f18a1023e042884700da3acc01f8f931d3e1ccc61c8ef50e62443c6be852510d611240b381150f1e05fc56e95411d4a10bc0478faa810b045474f88470cfa1d1c00a80851d661ad494940858ec619f43a380150362211c79c8e9f0e6630e477a8731221e00fc7c987030f1e200c3c088671afa149424d8fab0102021443f858f20c21f246e989a70f2236b4458912527fe5504752834d128a212443090ae89370164336884f0322190431f849b0b161d0c29b89e31fc51d8e4238f39022a1d8c74f4167a22e111c1aa88690a4a1f2c0b34747908e3ce408a8e9f0e8e1d8e34b869b25263aca3a3c8471d3e1cc4887861f0afe045401f8f931bba11bc6948eb288df1e3c5f18746822b1dec74f87331872211c77a8731022a129c759843b02d221a401f8f930e06200c50b8167077905a6423803f17c63e4a0b3d10f222e091c7de8303107e0d3414282190dee55040248dd307e24ffc1d1912526f241ca08ac43b1d3e1ccc61c88471dea19f401f8f930e06200c29283550ef6278c50b81151776091c0b392451d65059e3c8843b0f1e211c036845f1e72086c2bf954f0856059a08ac791134e149421d88471f261e3c0d8846f00da3ce40b4808906aa102c2088bbb0762212421581f9022a0704320863f0936407233ec8471d3e1ccc77a803f1f261c0c3c7880305f619f421d845108ba3acc5da852506aa40ac7d58059085642041de4723976a21ac3c78e9f10061a847d580590ef60ef233ec8470e4619f475947239d3e1cc488788470eea01b494994051e721a5c2d4861f137119f6423803f1f262f8c4238e9f0e660bec398910f187200fc7c9878f0c3e023c7d58e151bba3f04aa0869b1e722ce4292c77b15050ef64f19244811f187c04080850d3e)) (q (ReplayFast.packedGroup 6 0xf7c09e44398c56148c29584eb1831099e2dc8a971366288c458891f095a1764260848f1f3e035c1338a3d058218b41a08d9b0be90b061fa80511d920a8c39a823f17a62ad2133c3df0b722a5c4d989ef027204f408781e1201228345af8ab484432afc37d82190df207945338221276e099c24684b1091e42749828a97268a0e6c04a83ef1d321d5c5af81d70259099e10c93b714f2176451189b313de099c1e783ef07e2294c51e82270a3a22c41ac8111123e0ecc2608279196d099e10c93b714f2176451189b313de0e8c06b810104ce28f4458891f098216e44dc851d022246ba133c21905ae0b841138d9b101e294c42f809907de2d241d18103237508860f28a67157e1bec10c86f9144626cc4f78aa3096e099c16d82e705c20884113881514a616c41f7945317fe0e6c53c8a890696455498b840884cf1be455184b714ce1bec10c8847144626cc4f78c75116222d457d890d0872099c42085d11e3614740f98a5313720fbca2985b117fe29e454493150811099e4d989ef069636d41cd83e314f1085e10c8a2313de035c1d183ef07e2294c9508a3c83cb2afc560878518d62afc5608785144626cc4f78217152e16e45d7826714ce0e140f2930d222645744dc41e58f0a32dc18186d30daa34fc0fe867518ea227c494896121ea237c11487d5134a022469c81e517e9099e5608abf0f0a085c54b8baf196e0c0c51189b304ce1b4436986d51a7e213455a8abb0cee19d417189291d2a361c13b873f06cd099e1818abf0b72187c56087851bf62ab451189b3261a1be48ae82e1095a12c49778a3d05822a247e09029125224941f0827b04ce142c381858f09bd0b0610c861f144627bc1b18bff07420f3c1f783e301ae294c53c827b235e04f408881e30a39085e55f821715821e1431382c10df212b46af85f48583189c36986d51a7e2ad455d865b16be419c2fc8e95098a4f7a10bcac1157e1e1453384f70bb2288c4d982c10452085c5294385885e19dc42942c18df61c04425884d0dae19dc33a842d17c9085e5608abf0f0a299c8968a8909ee37ec55686c1042e28f4727903b05820e1437d870116861b442568ab5237e2fe21c2c2771582299c27b8a2313660f7c81d87851a7e213433a8385116226e445386c319b10b065608abf0f0a288c578421795822afc3c28a67225a2a2427b8dfb155a288c02883f522d629e49c8834d20760b0408783bf047e085c578cabb26d23e5c36a8c648d8309dc560878514ce44b45448dfb155a288c4d98623147a01441fa916b14f24e441a682c1021e0efc11f82171576212c7278f970cea1b044dc4217842e2ad43728af10eae1cd489742178e062c0460c8219042e08ea160c78514ce13dc5118b5f05822ad2628c62725de419c2fd8e7b00a6025403d84e318a13ab625481da98d745cc6354ea58db245e274fc5b10f6a2f9a73cc265054924de49b80ac9ceb20fc1a890e50bc9393636a88b5116223dc44a849119ce1d543db82b69c63227c45888d9112a12440de45cb84520f742e587e705c643d4a834e1fa8fa51bc1e34e15832e066c09e4dd3949229740198a7e9b8b03d42fd4dc3803e1bb42a64db99c3e2cd26c1c69b155134a61b7884499230d8490b909c98a315cc291454d8eda1dc42cf854c988310642318461002930f61a68e30975f32e455f41cb8906122c0e58baf03d930e604a839c98031b9c37480948f1b0cb43c68cb697bf2aa43d98aa69713366c17a920096934efc55a4b3995662af43d88ab884cf01b4589955f1a7e14143c28267109a44b4967842b21b20d8459c8ab50f7e41bc1f18b490ac647b43804b4980da2ad45958cf896730d84580821926a52c4e9f68ab284cf0d546fc83a500da34fc2828785215a2134896842b04ce284c4ef8ab51dca1efc6a5426786aa42f458087bb0da627bc511931b15f622c498a88e504cd2c1eaaf92cf0e3241c456d89b315822ad469f85050f0a1b4c591931b101e213468292a895af3a6456d8eac944b12dc37e49f593ea358c32986570b3a00524fac17f162527a6859839a93ab0fc473a49b9901a205417083031251253e0768007293d244e74a8d8690af46bc5c48d968fcf1e2437d45ab8d32197c2d586c48ec72af424e8ab88e8f29d43d98a728e5b1b949a5472382120dba357c3551cd5149651980e71531136637381288937199c05d446f82d2474c6b58014877b138c61e430d8cee213a10dc70f061a1c22047cff10c0d02160478e9f08de1a5c04287af0436221c43e89210069086e23780850b22086c6e9808f077a211c887861f0f1e3acc69d86a11f5619dc7278fc1109e5504292819b27fe36e4892408588de1a5c10d8dd3007e350c04783bd108e443ca86878f0e161c2426a84d9010a3acc69d86a110d21dec3c88fab2702285c7278fc119222e14aa088e323224ffc5a29124810b374c0368085224a18a4303446f8436374c04783bd007e350c74f846f00da126c04287af0fce449438481690c52360a237c08f077a211c887803f1a863acc9a6808f077a211c887861f1bba3acc01f8d432a1a300423791b489370ef4423910f0c3e00fc74f877500da221c79c86610d8a16a44178835068e1cf2237c21b1ba6211c4358be308764e047c983692041086e01f8d43011e0ef4423910f0c3e54346008e9f0eea1dec357821b1d66) (q (ReplayFast.packedGroup 6 0x228c475891112c612f410b8d69065a3ecc02783b3075e4c44098844d262a16c43674217901e20546fc85b10fa9070655181e50cb619bc33981c110be1dd40c986d110761b5c36a8abb042e43ac14f8a96842f085c2f18700853f38fc55185e9095a1034133d09d1089070655186730cde2afc51189b313de299c133829f05820704368883d0da63f2c55a83cf27220f74529837b8e6a099408592b883832afc551867314ce099c14f8a23136627bc0c981c10eba28f2160c7490bd220ec9ac8f1a853f2a8c51189b313de2a5c4b8936b0bd1099e5338aa30ce619bc55f8a23136627bc07380e10bc628f43a490f503261bf43c482291efe229402581c116ea2a5a0e0c2670326079442381c1157d091e1338a791546064c55f81e5108e0a7c5339391069a397c07480e7147a0b040e0c4f70382091a160caa3144626cc4f78a9712e24dac2f2429f95462afc0c9878703662a5c4b885b9168a17ac2f286cf032a173c10b4267954607940c9877504ce06cc9e1885f12e2035c32d85ea84cf2a8c0c98abf144626cc4f78a6704ce28f43ae83df01ce257472f426794ce2a8c55f81930f12288c4d989ef025e099c54b89710b722d1428682290446012c8ee893684cf13dc0e083eb0c5645ac9c48c69159607a400a8ac90b423d72123caa314ce1e1c51189b313de29e49c8834d0c56099c12486f7045242e41238a5284cf299c51189b313de00147c0824787ea014480b8ae483832a5c0d981e5157e064c3bb8abb0eea0704123885f0d16189c0919091136217ec2628128848f2afc0c9877703ca06cc5338abb0f0e1e243ba8a23136627bc53c9391069a25fc55686271a46086437b82290446294c42f8d9b06820be41628a8910820dec2e988f511623c740efc425289907065338abf0f12288c4d989ef1546070437e8223126e19cc8678dea83832afc3c481c11546299c54b877715761dd451189b313de1bdc0ef82470eba048c51e4247895a2a8c51189b313de2c1412381ef21ca3fd4544844f1a39091e09482218dd6152c74d92ba83bf299c53c939107fd07065518a67144626cc4f78e3f15da2c1450c8e75108106ce0f28abf03261ddc55d87890eea216442f865b03662a8c0e081df0442091c57685e504ce506c4204267944626cc4f783f108e628f45e38add01ca036c5448ea521c9091e42f865b03be29e4551885f16061a1c06b810f048e1bf410c94591ade4c144188ff91701091e06b8a23136627bc256840d213a4c141ce93a104660f3c1f88a5312da02d451e8a8901ca0d5474090e484432afc3bb8abb0eea217c32d81df14f2043c5518789108e288c4d989ef0bd6179c4ae84ad0ba22bb4206868716064274110839d27420f3c1f88a53076628f4121813703c64392110d3df132e08cc13341df95464f0c06b85eb0bce12b4576840d13624f7a0e0caa30eee2aec3ba885f0cb607041b083e32786035c2f38aed1612487c928884483832a8c3ba885f0cb61e244d989ef14f2070436286c9101620140ef812f0c2e0f64729822114a60fbc82a941b15da42ac09885e68443091c1428281026a386a0efca3d0236294c6828c1f1569070634b81c1147a046c315860909aa13ac74c41c18d2e29e43ba885f0cb61e1c3c4812f07b2077c556905514a608840e081c313220ed41258ab4844304bc34b8a79144627bc4c88ab51d322c8c2c688c312aa1a9a0efc12f0d2e2a8c51189b30b9a1a6434e85e50bce12dc07280db257e264455a41b383ca2afc0c9877510be25fc3448aad0c4e44f451e81b30d2e1a743ab857d156a068c52983e10c16288c4f7810f03be29e4095951f0c0d077e682824b07660ed41aa8914836744f451e877512fe2ab455f87771576217c32d8789144626cc4f786c50d9233c42d481e11bd6394c46981b3021e077c53c83d921560d641aa816d107e18fa0efd13d0d120d849e18b090256068c2f9951f1b0106ce3138b5f156a086c26a860c83272afc0f288470df61be410c84ad0442064c2d485b90b622a5c0d981df14ce099c51e81e30d921a5c1608627053d0b060f2884704ce28f40f186c90d2e062c55180e505824fa41e783ef026e360408789908583135427184eb213a0e6c1f783e31d310a7e2be839b07de014c2918c490a55099e1f883a3073604048538361213a2bb420684e30c5649ba0efca97095a086451189b313de08a41118a5303be176425b894b0bce2c146448aed114a013c1338a3d00a210e2133c1e30d81077e5298375152e062c2568a2313de2a8c0ef86310c4e419c2fd8d9b0d12035c1a08267147a42440f18cf107be2d7c34e813d156a013c5068df484cf0b0402884d517d1077e14f8aac83672afc2dc8a97095a196c33990671545064e0c58abf0df212b437d821903be196c0cc86630ce61b345568aa30d2e064c0d9862920a106ce42393b7237606ca0efc80d102a0c0c03086fb0432288c4d989ef0d9e1b140f181df1a7228f40468acf12060cbc889821f14ce0fc41d18101214e3f4c5514221957e1bec10c86f9144626cc4f7822100ca158c25a855d1f1e40fc36788151a7206dc1818d551af20234481832f2226087c1f0827914ce22549db8a7906b204441d94221957e1be437d821903ca288c4d989ef044208a4111822b14a626e463a88b10b72229c02782671546261478d915e8d83) (ReplayFast.packedGroup 6 0x250c5d7c0ab0d2e404450581231eba183c31584d51b5a281a4a1cf11058303bc4fb861f05821cdc50342c181de27dc30f833d140d00b607789f716e200b4431837d12860b0450f4943910e2ef465642c18cc24132016c0ef13ee0f3c01689f307b227fc1608a1f06c22dc405380ab209a196c3308671141e282c8f78a170d9a1a5c1c642c1868e4f0c4448c1d09161164958402d944603bc4fb8347079e00b44ff83611286287c9db924d1112307411a8bdb221a51742df82c0928703bc4fb811b16e22eba016c94301de27dc08d8b71079e0e945f2802d175e287a016c34711123074245937103d607a42e2802d17b64ad25f2c943074a03bc4fb811b16e20d1c1e78baf143e22243cf8483091613ec9b881e90ae64ad40164baf814e02ac84d86cf095a19c49778a0a928703bc4fb811b140e2dc49ff894314150b0607789f7106a20e43d782c11b0a283a363c7af01de27dc05280ab0f661ee450b8a1304ca1b943978bd109aa1cd48244093812603ea077c6c707c227cc1eb89ff07ba27ec66e83cf01de09dc2fb87d5040a2eba5e1c369248d2b2e3dc90708d8f41944fd807d00fe016c040805900ba03bc67c80a9014a0a1412589ff06c23f1c10c80a70d8d28261b08a088d8f0e841cd80d707ce2f0c4f9422f8d3644aa077d50901de0fc45f2836113fe0d8c501805b0102017403f805900fa08bcaa782771596287c363843b0882288c6b8888524f52b2e077822f17ca347c1a5805b0102017403f805900fa553c7e382190ef62d2436a86f91082176c56583a28d8f02a405586c710b21dd48718ae48d8f22144448a231cca286a077cbe506c227fc1b18a0300b6020402e807f00b201f4117954f0d8e03bc50f88851112288c12b8a1a81df27cc02d808100ba01fc02c807d045e553c0778bf914351b1e02d808100ba01fc02c807d045e553c6258a1b0d8e2fe450f46c793e64cfc5f2909d1a3e1b1a635c4c50be91b1e05280a7015604ec08784f10c1e216c34b865b0d8d312e4f9822f17ca0d2c02d808100ba01fc02c807d2a9e03bc50f8c4b164a216c5058b031cd6283a077cbe5213a123411783751a3e0d2c02d808100ba01fc02c807d2a9e09dc4db80a9014a25ec7e3828503e2482c3988a070daa18944208c6b017a1dec62a8f1f01dd347e5f28cdd87ba0f5c4fd836113fd2f9602d808100ba01fc02c807d045e553c5f282190daa347c66e8a1a9a3f542468f8a1f17ca08647e383d707c227fc4f993c31866035c0808b71141e333c5054d1f80b6017403e807f010201645f28219045e3e5caa74cd9941e1a6c5114bf9815202ac5fc4be597ca5422635c0a5014e0f8409e4bf98ef220525f2cbaf0742035c5b880a5014e04f44f983f107352ebe1e7839a974f196c5a4c085109508be1178a1f2a121b945a44b75815202ac8414b4996922dc630a861f0c46282c503913d13e52d26788904d0d2e196c3308a0f1a3e099a117c6e5045e0f5c1ee89ff112627ea117cf4d143608bc37280a9014a41c414287af174d08be11783d707ba27fc57889fa847b12f4286422f84ee08bc11e89ff15e30d84584423d84ee02a4052822f050a3f1c11f8219047a2bc45a4873f07421b941b1909d140613946378c0914452d2637280a501561f5c398904f0e5d2bc6584861115e24272587c4c50bf52bc63728af0847b02a40528285047e3f1c13b822f0dca2c2484e823d0c222bc6278872f0c0e4b34306423d81ae0294053813d13e604045058af10eea1bdc2f585e90cb6173411e8a0e95e302a405590eb140e1cc4572c81514352b2e0808a0a92db1b94397929f0791253e836832e90a72b049cd86b08ca317f42568b70884f42740d1440fa2a21b221c6cd1f0c9e42742a181a285d3152c1b740ed9f8203b4014825d084e0d3c5b7912d109e0ba42b3889f0de623644208651071a001c0f9840e8ca3109c42780ed298219440f98639071b03b489682e9084e213c2b3825d005222d447b889f11b20d3c655944d018a05bc04381bb12d908061f48e78833b519430740ed869e109c1c6884f033a009c64582010bba02f442983df01d9214e213884f225a159c12e88c92076227a100c42719160f7c1a7912d010a1d04213838d084e213c0ce912d0ace009c12e834f2076430444f88b511b2232447b894f289a199c8448427109e44b41a785dd01c221040b781bb29821944429820092db421ca6049558f0a2a7a48ac06d122a221c0368915202a44b404287d90eea21e421d94c1055e1db43728aa51eaa00d248ac427225a1e145b78aa890a7021c0b7425d884e0d3c42980d707120f7c4f983d513fe016c1c6822304320f3c80689f71f5a282c4db897b225a213c6558775010a1e14379865b143621041a3825d141e18e443088f52899097611e82c101ea097415248df8e66467a429cfad1416109c427865b0bf217f425686110c4e426a24ac4930929202e38086fb0976431c87a8e1505c631d205dcaa31582199c51189b313de02ea3eac3610bee459c7a346c38c2a2c142f28a1921c91b0626291ff0bf516c67478094896b29e41eb8a52881b27f41d043ff9d5655ca196c17f161d0b063998c18853f16c434c86c4848f2f1c4c842179546085c2f3883b048d085e3a087031546036c07283d9157e288c4d989ef048e20ec41e86d921ea3f642f28e7d21ca))))) (q (q (q (ReplayFast.packedGroup 6 0x18d44f789d700720edc1df83b3138e0d2c30a8219139e00dc01c83a1216e035c09c89be8c6b275c30a86ab13861fdc4e583d70fbe271c31a806d13b6173401d803700720a0c10c85e70766035c1aa8d6f139d1fde01d86ab138600dc3ef89c70fee275c30a8283043218d403689db0b9a179c06b93848fef116c0aa47df8d56270c0f389df06ea0f7400788168d571e644eb806d13b6197435589c70b9a079c4ef8c5d137e47544e583d5102d1e660f389df0e661cd44f3874d86fa274a355c1e713be1aac39a8fa713c601b44ed871723d627aa38bc88524ad1c1639a84eb0c560472355c9d70c6a01b44ed85cd19ca274a31ac06d0cba276a2cacc2904d309a40b4437d89ee187c82d433587da30520aac3e107ae0552160c0d7137e189409c425d9a4e0b0427180fa83cf00ec01e8bd282ab26fc1b689ca81df205c4e340b788ba1aaa055c3572a3502a61b08265251e0f949448efb25a60e72052c2cd058a05ec0b8854100f5020639b919e80ff37542ca883680fb2e1c3568bc71702448202ec9792ac21db202dc6791ded009601680251eda013a02cc02d004a00dc5a6402d814a03bc4fb823f005a016c02e807d00fe020402c80ab2a9e079c64f8a1304be098c0548a1b02aa02dc4ff825d08760ebc1da886b069a043c34b89fb0e2e183a12ec0ef13ee02a450d834704ba287c4448bbd090d097605280ef13ee08fc02d805d00fa01fc04080590156553c0f38c9f1426097c13180a91436055462f825d0f5e1f843f18867166239cc34b852d0c6a0cd4507425d98be196c07789f70e66029412f826323d6283c8f388311621079e0548a1b01560554511805b00ba01f403f808100b2029411f8887094e115467c8d2b23e5055602d805d00fa01fc04080592a9e1b54052823f016e27fc0168a0306aa2804420837d0b9a282c62691eb143d02ae0548a1b005a016c02e807d00fe020402c80a5047e02dc4ff80ab19f247cc3d78155140628045dd8a230876221c43c415580b6017403e807f0102016401680a5047e02ac67c91f30f5e02dc4ac80a9143627fc07789f702aa10ec9f783af1d720d344fd8f59034a499a0aac0a914363d3450f805b00ba01f403f808100b2029411f80ab19f247cc3d780b70da625640548a1b083a10645f8884306960dbc3ba879715de1e643b9884109421fdc69a926d0bfa282a055c0a91436029411f80b713fe00b40558a0314022eec511843b110e2e6a055c0ef13ee1ccc1a38c251e121f5c37280a504be098cac1807b23ce4a341b7817508a6079c8908eac815302a40559071102a1ebc3ba87770f0a285c50f81551426097401680b713fe029411f8a231402280c3d786e50eda0b143a688650e091d3601680b713fe029411f8a231402280c37283af069a35b44fd425d814a03bc4fb8263047e02dc4ff802d04ba10ec5dd845514050976052928b1101055683887af014a08fc05b87031bce288c4ac876d0dda4fbc053c88510f1029612e8a070c3e3c4434b825d140e00b405280a70156250c2858a0b09aa181c31481550c1d097605b89ff01de27dc12e8a1316b649cc27586e90dce1ebc8388a1b0fc61f7c40c9121144639cc307910314051c16a90838d9b36217a12ec0a9014e02ac1c68a0304ba286c40987af0f72288c1be845510f222044428697143e1984365425d81de27dc05380ab027a27cc12e8a1f1112188c36786c78cb6216a12ec0ef13ee04f44f9802d014a029c363810f04ba04ea363c0a70156097436686cf0d2e19c43a68a0a827b0d1c09e438d816e27fc07789f7014e02ac3638a1f16ea286c39b870501da221c4fd8a2316e21b34220869b0d9e1a5c5a98a0f0cb619c450b838d14151c1607789f7068e02dc4ff80ed13f60fbc152821916861dd4042919f0f5e1f6456d8a228d8f03bc4fb80a901561b1c511888510b21dd457288850e6e0d1c5de8c2b006a121a363c0b713fe11045bb8a1b189a282c05b89ff08822b2c50d8355005a2b6c5dd87051082173430a904d141e19c46198a1e84bb03bc4fb83470c3e188c50389f3027b0fd4762411982ea01ea05bc0b7118a1b1a05bc0ef13ee0fa405b89fb005a02940538119143e09745018ba522d6055208cc119027a286a0aac10f02a9231607d80b70c22231430f8ba9140d231630889f30c3a18945058a07098a39ec36046c781de27dc30f8615140e282c99f82c1824648b45a78f5f0b42443209ec0a701561b1c3668a230d2e35da08cc0a70156222408c89f3175e0b043664119816e27ec01680a5014e02ac311813d0d9a039c34b8a0b1aee3e0c66c40b781de27dc1f2836116e202dc08d8a071286437c50540b793e62dc41ba83a5005a029403e80a700b223445038943027a04ec80780b7118a0462468c9f316e200b405280a709ee04f409d80b700fa01fc02d808100b2017407789f7021e4a2467c8375074a26dc4bd811916f22334468823f11c63f644958bd309ba002c247822d0df9250e05280ab047900b607789f7014e02ac0168a1b17ca287c4a1888514462fe436389ff07aa0f644fd89f320e21ecc3dc8a171426010c6514bf981de27dc308862316e2187c4f989fb140e0f5402889ff19fa048c7ae8ac903d231a42d0801497cb00b45ba8a1a928700b450d80a9015637cc42c46c78d8e41c2016c02d13f60f7c4f983d513fe) (ReplayFast.packedGroup 6 0x3be01e811b010629b430a8a6f14da17341b18a6907e204bc32e80ef14f206e64428b3510b207ac87181e681df00dc5378eeb165612cc36487810aaa355201ec02d006e046c520898f007204bc27b806d186629e453a81b910860d2c1b1909d010629a4536803d192213947418b2b20de44dc6bc8acf114e03bc02688411fa618ac2be860d043e308497340398c5600e20dcc37d186629d201cc03907ae06e408d83f1268a0a141608a6f076a30cc1eb806d14f229b430a812f14ee3e9431acc6d109e12cc1ce80d70bd61594016803705d6200c4c784f71dae226c53895170cda45c472843b580da0fc453a837d111627a21bec3f1073a0e6c07e821900d6337c53991bb15c62bcc581823301e50b0601c83d703724d14536861507e219742e68b16850b00e41eb81b9268a29b430a83f103d60a1453b839d01ae0b0453a903317b630cc42e8a6f0cb63312160c1b907e200e41eb839d01ae4d1453686150582333c53742c180720f5c0dc83f1050a29dc1cd8219073a05440f481eb00da29e41be82c114e22f5c6808b688583046c1f8828904320b021bec21902360fc460c8289058301ac66f8a7315c6488c72b8188850b07a40ee803907ae06e49a28a6d025e4e3c1428a7500720f5c0dc9345271e34fa142c037005a185436486cf0b0a16a44c784f71006126c537806d07b629e43508c6d109e47ec17585bb127624f45908afb05f6066c88485eb09ce2d9a110cbab090906e601b803907ae020c536811b06c652e41a5898f03724e3c30a803b0b9a29bc315857d1f8208060368697204629e20dcc03907ae020c0dc8a6c810742743168082837300e41eb8a7702360d8ca5c909d0696210c2ec820114f200f464884e50e623a0c07788410b9a29bc315857d24f2152c9c98ae313f103be36a8a7315c618ac74b81b9044100f6016803716564274246834b131e13dc5388cef029e230c49686d3005a21042e884dd28d900e63158038807719c488a4039823600e4520812f01de291c30a803b14a601b4100803d14a108ee3ba8dfa840301b41f88885166a2164a5881eb21c642ca01dc11b0075079e24582f5069103be84e808382022c3a01dc363148635f434b857c8073046c9a28a470c2a046c9a283f10076020c528839d07363a0c06b8219046600e45818c332376293c66f8a4c8073046c01c408380764d1404140a98dd213ac60b872a8107020c374811b015234fc4258a4f1d760212054c671148d020e08d8a47025e292c369803d00da294c7388671006e00b40368a53217a293c4c3884f10960bac3ba8085230a4c640d88a4308564bc201ec02d006e291c4c3803c80770fc401d839c807b126c524403b81e6035c08d9345148e0fc41cd821900d6287401c8af3149a337c5278c3314a23bd46364039948e29248c98ccc806f00e401b803b007a272c1eb83d91386046c4df403d807600dc01c81e713be00f44df83e113861cd4054403d807618d489e8038807700dc1e7803903ce277c4e383dd07aa0f7c4e189cb137e1cd4028810b04ca37343ef823a806f00e431a81e713be00ec01b8623137e44f47d080ee807700e41da89eb03ce277c04287851136279a01bc02d0c6a079c4ef80390eae1a5c27583b513d600ec01b89731bf6276c036883113de212c426886710d6377433a87af02e6270c7ab8283015e271c10c8981276e343a01cc1e713be00f431a8201138e02644e1874d13ce0ed44f58039079e0f841eb89bf13960d849198edd04322bbc7cb89e2807300b44e981e713be00f431a8201138e02644e1874d0eea0ed44f58083007600dc01c897305060a1410c82e1066223f416089cb076620f48ae889715f50b0631a8201138e274c01b803907c648cc16093a684030ed44f581e713be0df44e188170e9a279c1be89c3068e079c4ef873306ea00f41ea89cb0402409c104956086fb0f747ab403d93a60df401e481781da273c0a48816807b279c01e89d28f33454c00a403d876a27ac0f389df007a27bc0368887296a276c0aac0851bf500f631a861f076a27ac01b803d0a1616a428484ad007623440aa8799138624ac32d884b0dee365c46289bf25de271a495c635007217d42fe862901ae46bc4df48d1876a27ac0f389df0f5e1f5c43389e30d76317a0aac03b006e20bc419832908ee0d1c4e1828507ba05544e348c587ba3f221dac635076a23144e183e107ba0f5c4df89c72482272a462c1e713be1e6446289bf11a2271c1ea91d51395234697c8634918b079c4ef83d907be272c05489c6876b0ed44e38817007600dc4628ee91385231631a81e713be31344f3837d09b2274a1dac037007223144df8623253600ec01c93c313960ecc1da834b06aa10ec1ce83a1139e10641f7806a918b18d401d803902024d149e1834b0766272a3fbc43b182201c23efc6e91df518d64eb87f7137e187431a89c303ce277c01d803700721f7c4e984d913960f6440b83b30272271c1a580d727411366275873507d237445638cd109b11fde4eb81e713be18d44e1870513a61f7e30c8037007a3f5a355cdd70fc649da31ac63513de079c4ef86ab07ae0f841ee89cb137e271c75f836d249e276a355c27713ae1aac4e587df138e1fdc4df916d139e18d418489ee8fef00dc01c861d21091f7e35589cb006e00ec1418219276d1aae01b803b0506)) (q (ReplayFast.packedGroup 6 0x7ac0f4807b015202ec30381b909ce1e6205dc1eb00f6046c1f886b302d20cdc22e8483110e21bc2e38c49066e0fc40f5862b0176183417782f70466043c0a380c7064e02442918add047e12b456683b306aa4e5a054c1e9007a02cc315811b07e202a40f2888b03721a5c35b886b09ce10ec05d82f3090506e6624874c815307a401e803b0072046c1f8812f0e620d14054848303721adc00a874d08a214a20dcc62b09ce1d3405d82f70c9902a61a28731007244f401e81e90c5600ec08d83f1025e208c23c881d01521d3434b86b70b3a02ec177876f1a8606e48ce919883730d546be8aed108102ee1d1813f0c1902a640e873109aa139c21c801522ae0af4139832680ef02cc31583f100ee138c27385130aea057c0b0812101fa005403d833704661204245847108ba208c4454077807a02cc89e862b0236181c34683f1025e1a5c03b816908ba121424080a910de0cdc932807b01fa06bc951873a80ef01dc054843b10d62ab45518615017502a6242882d090101de0f2888b044100f63158349007a0f6c0dc8606807b18ac059820b00ee0d24413803b00720fc40548575065a005401e834b0afa18340dc810f067e35d201ec3f1041601dc31580b30692209c0548575065a005401e913d06fa1a5c0dc833f090210ec192925d00da549c43594fc86fb209c1f8839d28ba4e0c646432d8c5644f4354857d07fe5172054c62b016601b410580770692209c89e803b0072046c1f8812f003e07bc1b280a909a21484196837d0dda166440b482782421ab430445998b82166445548178b8e00548c2833f104e122a1bed199017e53f2196c32d007a20c400a85c11fb50d26036803b0072046c09784d509d6138c84e8439065a0df203bc20b016601b408d83f100f201dc44583488aeb03cc048815a80ef01e431583f107b6170c03b8363065a00f41be88310a4215dca20407782360f6c03b85278c5642c427589c90c1a1ba404840778b860f6c036862b007600e408d83f1025e149c0ad80770a4214a626a843880ef01dc7fc856b0aee195a293c5c307b601b4315812f08721354290856b0aee509a21cc02d006e3a6421c835515b635f422080bf205616440038f0288732a046528a42817f00b401b835515b635f42208f35222e40ac2c88f03011a030405f88f71082378c20882dd1fed082e059806d0076046c1f881eb03d2082c1ed85750a4e135427584e309ce427400a833f0a5205440798e99102e170c21c8579230a20cc5619198902f01ec119839a8a53138c84e83f10739149e1ed85750c56149c2e185290fbf051c306452783d618ac89e83f10d2a01ec3ef83a3046618340a38ff901223b6429347df8c5605442938c4f284d1d36315857d0c1204fc1ce457583d20df42ba8831051115d61b183f108a2358c8ce82bd05960b1ca8a839d0302170c0a88ced26050df61b184e309ce00542288d63233a0b1c0c0420b83d201b4059862b07e2222c0dc857d0512139c105937300290a263158606841702cc0f4806d0076077489e812f09d6139c00a82fb005a00dc0f291db0826557c58386150d420d542208b1318da47ec5f58fc1208e3f420dcc8310d2e01b4059888b227a00ec1f881b906c64dca0dcc06d177e0792059c62b0076046c1f881b900da30cc10581e90166054409f8c1f18320a242be92970c120e6c00a84d50f5248c423c847f00d615d2144c62b0032138c74280f2816730cc42383a3073a3a1484e857d00d6287457980b2841730cc423862b02360fc4144839d0afa02cc105868707690a26619862b02360fc407e820b0afa0e6c144885f076a193c17b949085130fc4315857d07362c0c1198e2101e5082e619884707e202cc41883b515c600f45818647066e4f0424041b9a27a046c1be811b227a06e401d80390726082c315811b07e20e741cd8151027e1d3404f84e7252e252477085a50e760a24397474d84160fc41ce813f073607a40f5811b227a06e4315803b0d6e00543048b3509aa13ac271847908fe48c407982070aeb467419387af15ad082e44b83f102361d3489e81b90c5621541da820b10860d8c84e857d09c6183409086b71d7a4dc42bc848105ea1e9a105c11b07e21d3442a83b50eea44f40dc839d07360bdca2e820b23d215e42ba87df234e13ac40b872e912f046c89e81b9007600e41f8885f07260e741cd80fd0d1e01e42b985770ada1f7c44b88af0417082c11b48af8432046ca3f88af09aa3a64895869b044922be315873b0a41225e08d83f1051213ac8f4806b0e5e1dc440bcd892afe12023efc62b013e139c4a485210a46050494b85a5046e1cec105872e872718ac421834b06c60d9484e857d09c61a5c306810f02420ecc35b823f1936524c4f8839329191d360f3885883730fc40dc466d910e01b41f88363172a115491488af03d20424956863581e60e72272c31313750ed674191ba86fb22247418b34858300dc3c08ddd1bb508062f39059153103be20484110322406a01ec451233a0c4c240403b807a00ec32d90ef1f4900ee01b803d14ee263c42780ef06960d8c0418a6914da10ac30a803b0b9a29bc31582010af903be1f8803d14ee046c520934514da3e940778cd714e903be01b802d14da263c0978615093629bc036863514f100f61f8803d14de03bc1ce934501ae29b4142c5cd24d5) (q (ReplayFast.packedGroup 6 0x273e01680371e01273601692da939700b401b905c939300b401b8f6e938f00dc0168b84938700b401b92f0937f00b46d2494d805a00dc4a6475d806e00b43ae49bb805a37aa4dbc037005a53aa4a2c02d1289268601b8e52930b00dc0168d4a930300dc0168ad28b5f00b401b85ae92f700dc0168aea92ef00b401b8c8692e700dc01690e4929700b477e4249805a09224a1c02d006e380a49fc02d25311e2e016878a925700b489f4929805a4afa490c02d1251236e0168f6891a300b4a83488d806e2232462c02d006e4b92461c02d006e252a45ac037005a2d52086c02d006e0432459c02d130122c60168c64915f00dc99e48ad806e24fa455c02d006e328244fc02d006e491244bc02d006e4c5244ac037005a3c7243ac03721e921be01b802d11b519ae01680370cd52186016923c906300b491d482d806e00b48574827805a00dc8bb481d806e00b47764817806e21823fec02d1b5d1f7e01b914e8a3b00dc016851c8f3300dc01689848e9b00b401b89768e8f00dc4d0418d805a00dc0c6473b805a273238cc02d205105ae01b802d02d51c5e01b802d1b651c5601b8fd28d1b00dc78d464d805a3dfa2ccc02d1eed164e01680371e5515d601b8fd88ad300b401b8b7a8aa300dc0168fb48a5700b401b8fb88a5300dc01690428a3f00b401b8f268a2700dc0168fd08a0f00dc6aa447b806e4022238c0372045119e01b802d1e05003601b800c887300dc64443ff806e00b47a043db806e22521c9c03715e90df601b802d159d0dce01b802d1af10d7e016803716410d2601b802d11850cde01b802d1165023601b802d01190cb6016889e864f00b445a4067805a019a176c02d11610b660168afa851300b463a4273805a00dc456426f805a2b52110ca4b217a293a10bc03706bd082e7cb820a807f00fc425420b95423e8c79086fc8383434c59a41b99dca2ad20d9c7370a41064e3b9859d1e6d062655a86d3032505468ed9205156901f603e8ecf1c4901f63b9859d0d6e3cdc04d801f04dd00ee01d869709d60064036816922161fd44e095b502a23b3c0c48d8b00fa565c3b6852d0eea212c20a8f8b1555062601d81510d6a00645af8c471089054601d81692b6a00643fa89c100a613ac642845d221601b442186e70dca43fc03e86270e3a025484f847b0e2a489c1d0407da6da39bc6c58151082a212c53b8aab15720d5c735403b8076062467a807c831313ac71b8c6f1f4e52d422e873508e64bb40518c1680fb00ec03680190eae39bc03e81ef0dd246fc0a8818780da22146dc4151805a00dc76d8e4b1b164db420a884b14ee2aac528932d1f462ae451d8b1d02a21734142822722aa32640728e3080fb00ec03680190eae13ac3078bc7172a01f438b8d8b26da399c20a884b02a329dc55586af157101f6275860f00fa02ec890809b013a00ec036875704de406439793510f5e3a6c29685510ada35c46c5909680fb00ec00c84eb0c1e48646239271073a2204239887680770064275803b08ce01f43079219213a4e820a3c7350dca0bb203ec0190eae01f44c841419cc6062203ec03b08ce427400c9219074200ec233909d00322f1c90c807d030e1d5c09680c90dca1b4410c823700f201d40a083730a0d05063ab803b08ce01e400c8bc7021e39bcad3921b0ca6147c2c98eab2682050437d814729ae54c43bb81511505061e20f806b074101f601d846704cd00ee275860f00761cc405d807d1922211205dc6e70dd2448203ec4eb0c1e072440c8bfb00770064275860f178e206456e8757003239bc01d84eb0c1e043c0d8807d0282517c05d8631028e1c640c38a832afa14b490d4187805a00dc56d906f0d3e29cca9888c32afa561c7504147a8be21940a3874702a33cd41db8edb047e49ca0a3ca831cca2a1205dc0bb00ed05060d986d5157502eea2f869b17bd01f601d84eb01361b945e5872f0e6a3a4c137403b803213ac04d809d0ffa1b9401d8e9300f900ee27588190c1e1d5c00c87af178e026c04e87fd15ba01dc01d40b3a32a4f7a01dce6f007502a642587850e3100ee0e0803a80ef219c6c28eeb15b629fa01dce6f14f2085c51e401987e200ec00c84e3015100661f8803b07460064315860d028201dc054d09d073501de26185230ad221d201dc01900f2046c01d8236807b07a4090815a80770fc47424039910e24843cc4019807a18ac03b8019015202cc01c81e90d6e1f7c7704039815218ac30680b3015200f403b8019227a18ac08d83f102421adc77085970b4a050429083a301760fc41d1803d007600e408d807505e6489417780c7090220cc1c9841f26e102ce14480a9807a01dc00c80b30c5600ec01c811b07e2135427584e309ce02a40a381eb00f6182c09f809104660e8a0a3c3f1025e10e43058121002a11442428481067e222a054c3f10d6e18140f481d902b6121424080fd1a8e222a00cc62b227a0fc405486b302d21ad422e81b903d601ec19b8483110e171c00c84e30c0a42746ab8187028e0544268852a828f42741d1823301a90066315860d028e00620dcc16908ba1acc315913d02360fc42428481110e0cdc2e3807b01fa056c1d186050a4202ee16c8236815318ac89e811b07e2181c6b584670c16139c00a915308ba13442e3852b028e120419b8d89110101de01e862b007600e408d83f100ee) (ReplayFast.packedGroup 6 0x360a17cca97156a28f45298a790496365a174c077156a294c6828a7885a700b4626938d10be0b0c3458d9b268a038c0a993c30d12068c4bf80310dd61db43d78077156a294c6838a7882a70254375876d0ee24f342cf81ed002a516418c83970901038e42f82c3271a3c3c6268473073a0254375876d0ee24d943ff40319e1e0d8c17480e310be366c1628d41223211cc018839c81c70d8c7878ae30f363b7408181a308e635bc035919c805b31349c68f0f15a62b5c2f9815305d200b432d8d9b05ae0b4c42a82f9151a2a94519899f01c61ee47f4894285f3364450542d393562a4c51c8ab11b062aa41698f4f1fd2428467887cf015500b662685f302a62b4c17c82e9271a217c8dd877503164a44856802d15262ac46c18f4f17c248145a184ad0962088c11585fd05120bb406b8393102e0d4c39442e98d0246ec0bc90d505d227d217cca631fca361452e897f0eea22d20a9c5f3189a0be40a98fe51b0a29720a9cc4d15ae17cc17c8ad302a626ac5498a391562360c5428aa91726053c1ef8cf11e9e0d3c91c851e82a717cc17c8153141600b43ba885f0cb6364217cc5f315ae313434091bb10be062c3ba84b905f222d453144b994f62a149438a8085f342b41a782f9152628e45588b2b029e0f7c677920524720d7c25d828885f30be41ef8a2f250e28d217cc03320de2cac89b835f11f60be440788150f7216e454742f98972253a0a9ca8d154a297453f85b90f7200cc4338b770d421a7c221835f289e204c47d894e81c7217c4bf865b151a28cc2dc8cc8805b31342f98ad3116a2b5c9c685b507be00b40a9818b01c6323c57191bb0cb6366c1a089b9058a0be410c838b069620fc82c49b98cb60eb470b4153941600b40a983f91371282e6c78a8e937336143dc85b90d362e4c772881517ea10ec1f48df6916b29647f28cb88b6b18c48e78d0b1469054e8569099005a09dc45a87b91416342c40686a502a616d41af94c3051122d684c8a8f0b7232e434d8b93102a1f045fa8f4f124207844dc82e3135a271a016c3df215a22d45478a4b0b7208a40248815134a00b245ac6311a16346492545f395ae2b4c9c68c4d157e299c51e8aed155a17cc45a8be58eea062245ad38d156a2a5c6268abf0b7226cc42f865b1b3634dc14f86cf05ae0b1434e81e317ca294c7b581890976250c16c88b497cb0b5c55a8abf13664cbc10c89a503121b4c8c5878712512bb69c68c4d03121dd44bf4ad7989a056a569cc4d02b63a322f9d38d189a2a5c30f85f30cb61ef665781888be74e3454b8a67189a2ad4556815b147a0f7c5448c8f0c3e26cc69b829f0d3a06244dd89430f7a0d7a20bc7b925010b4e5548d85157d056e787938d0c522b4c0ad8ad7180a366c344868105a617cc9c494690cb6001453d83ad1a6d0b4e16293f10a9a48242a38aed0c0d056e787862915a64e345f2885f1b361a2434082c3058a0b4c1b780f50122106423c847302b50b4e31484c509c61bac60c912905a62bb420b852297cb18a45f48a8517ca138c60a4be59e1e18a45698be501fe03d416191ba97cb4e34544862917ca29fc34d8f0f15a617e4161809116be342c5404c059e1e2b4c42f45f390be0fd456b8be5271a366c34482c3068230142f980f51832308400a86b726ca27e48ba9209027e1822610cd3d08b2567a60cc4ed1bf930161fa9129007a301424f8c159592567a602c0910a9a0afc00a8c9b0c152b5e37586ed01ea2b5c6e24be997ca30141fa805117f22b8c8dd82c317d21bac07a809102b92fa634482c305a62fa4894815d098a02425f4c0f509c62fa2602d38d00092fe607f895897cb1a0491a91ba977f1d5c27586ad13c92ebe07b885e975320f41a883530dfa0034a794b9b8d162f6a161c6891b361a041618dc292b30fd468947dd84ea25643ee876c970f1e149a14b858da633ca5c0c331064e240a5bdc81710812de67f782fc82bf071c0e7815e96eb1ddc96842fd8f623164ab18f8f101e0bf46334b718d361a5c54c8a331ebe29ba5b3c4e700292d6e33b80aa96ab1efc1be4b4d80962c864538372963b1294276947e962f33dc1b7472380da107420c8db70e452c461b98b6504a52c3e7f0875716be1cc43f0912e939f0acc15889ce960f3d9c581cb5706e52bee07d8129232d2bd6511853695e724bc1444aeda2221ada575c10107e6366a572c6b323a52b5e8dc86890bf10d961b2948e87e70fcc97b47138e262b5a56cc0950bf12b563728ad495af4bf44224ad58fd61dca569c85528b62b8a17cc85f05f2366a567c89508152b2e3738e9a958f2f6c42e8d9b068a4802511c93106f911b6235846c943f03fc0d74a1b83ae311a50bc6ed0ee1284e1b183612829283e52e919d14fd282e3dc906d101d280e1b48a030029281e11880b09407118c20d49ff94c20f5453949fb8efa09224fbd1f31569143e287838693e7221c22d887c93e3191432088170cc60bb24f7c0910c1527ae5de8c0493d30f6c1b949e78da62a6a4a5c63f0c7a35f44a5480b87260a22055c35f051100de01b80aa805b00b401b880a8d8700dc01686c293c700b477f4937805a00dc49b49df805a00dc72645cb805a00dc2e549db806e00b49b5449b806e00b424d4729805a00dc39449b9805a26e23a4c02d0e910bf601b802d05f9275e01b802d2639274e01b802d15b1)))) (q (q (ReplayFast.packedGroup 6 0xd841cd93c307c60d84270820514122ab41e2843b221a21ac34b91d289c302542628219025e08dc7cb82f3154e1bac44684e11bf922361f18361221a120441081c92115151e1f183030c4a01246cb8f97047e2a9c3758139021e0f2c88685470ee11e2e5cf8ad887e741bc1af878a86070f3c1818a4907c20f5c5198a6f22d6320c1818a4907c20f5c5378ca115320f3c4238d8b0c2a0fcc25e8a8d10961bc425b878f010a1e448658aa91466267c53f8fc1051222340f7889b0fa932869208a3299230f6408d8a3286070c0c4238d8b10961e14554878f0f220c0c54c861517e62a9c4238d8b19060f3c4cf884f07e61bc425e8a8d023628cc1ec8a6f17424c4c5528aad1a7639c496e84cd138632260cb86ce87e717942f580d728e61d2a181cc83060629bc1ec8a33020232243ba8085272a0fcc4218f6525dd3226080884b0cb6054c580c2191f0e17f2181cc89151a320c13b899f06c232445548ca114662c0453f81a31f8214142a98327120616e43c28d2d196e0c0c1974ca199060f3c86f4c919922320c1e7836121bd32461e78c8306c24c4c5568c9114fe113c9218add038e2082644cc83023628cc1ec8a6f06c232245549313155a324453f844f0836326e70492429923320c1b083cf133e47bc7e0903d154e2cac5d08aa5191b1b4c73889c29913320c08d8a3307b229bc1b081a30aa613dc2ec899f191229fc3c28d3f0cee1414176891f28a608646f44c8999060f3c1b18b0121be28ca580cc83079e0f645378bff089e39a410c8b011549320e6418a5c990f1bec1c0884c99070f7c51983d514de0f3c8b58c4b81da29fa58ad0f106e50d5e67f8357075d07ce3c28c571f2e3a8436a87b70ac60a24478892f1da61d540f982b695f342f455686d3133e312c52e930d043228347f78af9146639dc9db8a6f07b22c5453f871906aa0d7c21f8f8c962b4edc537836301622e541d08a4920ea34143d78b1498eb066c4594af984322be40a98a9898cb184430f86150c462a3454c90bf1465312e36986fb0da610b4217899f141a312c65b88b09897444c490915d1161232e40788cb124131260f88b10871f2a6481d899f218e0e3c1c3884f109a035c1a8865b0ace0a241c986fd231612b47be8a8c986745b451946df8dbe0f6a614ca8d003228ca60ac4b70dea00dc4204af98bb22bfc69f48ed8fae20ca07cc5f50bf2132407c807a8e774b7425989c68e534b74160472190820d7439445ad94d616b4539872114ea01b45378af914ee23b44428a710f6234c465c47218b5a313453b806d02aa29ba2d6c62900da29bc308898f14563054538862714d64e3453b86611c1e37ec53a87910e421a5c42886c90d8a1cec17d81e10b5a0d7a390c7d90e41308684e8d86982b01b453794b5110e29d4707938d14ed30163698bd304362c42238c4b10df10bf662c90a30a660bf2234cddd0d8a212c42784710ac221820e0c363166a07049ec81a7040e11a24e6ca4900da294a467c8cf022d272e1f08f988bc708a433989cd0bc6272a5f4c25916ca0bb25f0c7f102d12ece1a690aa8b5701942d58f8f0f0e16dc32f88150d8a0c0c34e832f1737023448146658a5e199431e479f87ea39720d5d3490f3e06ac6f7479f8f3e1f0c5cd479fa69235144448bb327561e7c03d885d0eea350c8898e8314bd1e7e9a488890f3d2ece5d9934897374d245cd93ab17670d1c1fa84fa97374d244448b9b0f3f1e7c42e4b9b84ee3514444807b10ba1dd46a191131d0629825c1ca01048602fa414c481105212120d5d34917b62e6c3438bb30f8606ac5c18a3483574d245ed868717362ecc3e18aa50d362a6c8d681ad0f42196c0d594dd1afa29c49e18c5d234906ae0d5888917c12e0e9a48bdb0d0e2e6c5d987c3154a1a6c0d587a111122e0ca6e8be186722eac88f4b8390c622246be8a71249a0fac5c1800497672abc54e8827154d2bb65258d7f14990c0633a830095d329840738a3695af0f6c4994ad38dd21b9c31a4a21803a0242505d10714c127d629b81bc9373233434c869d06fa045c855497f9bc205a210bc895042d250e34d886b0f02053c31f81bb138d22d605c818f02d91ffe46a837c8fcb1334365479b8856147a394c8410e9e1d441ad85330a5e0ac440545f38f020df22dad1951981167e5508d8b1b8d0be617c8abc8a9b21bc14444cd90fe0d7c8d044b986ca0252250c0d90ae911f626086fc872316841e481d914410be65508d8b204a340a174c31b1c490b4e1028270858723cc1be42bf81c203a4405429b90f621dc3f2803480ff0d1c399807f0e49054622f829a81c73134787938d005a00c4071885515c61e6c3ce81032786054497c83b482a3040c39c877500aa05442fe91b7099a127c250801f143a0fbc0d182bf08fe0aac6588274857f06bc6418bc71d824fac307415182060e841d185fd213a11f4256849f035e05445e38bb281c700b4018938d189a25fc42f82c31b36038c17782bf276e09d40a9805512ae0b4c8ed841700ed0b4e7468a97157e28f40c48a5305f216e437b908e82a70fc46d140e3805a217c6cd938d189a038c421909d0eda1dc49e684a10b3e00549b2945906320e541c885fb090218a457440e3805a217c3448d9b0d164e34018897f058631349a281a301c6054c1d093c304320b4c2a686d105d20be48ed8417882e) (ReplayFast.packedGroup 6 0xd404d845d038e0a6e442896d063221e20e3c03508ba13540e581c709d62a9458d94171552092c19f8887173e29220e3c1c7006a117426a81cb151a0a6c44395b5154a505c1258be914910c3632d85f51b150a6e55580350bfe181434b82fb133e2aa45fa8d370ef235ec65c8cb703ba362c3da82e313aa1c5c51941c7806a117426a915315521604440403589aa071c27384eb154a1b6c58d8cbf0e122aa455687af10a2221c01a887c838f13540e38aa505362c6c554429b838e2a9426a8cbf155a2144443829a838f2a3427984f11e1642740e3830d14920fbc1cb430d83de13c484e861f09aa072c3a0899f07ae0e5c1f88a330092365428585b90aba2aa44f98aab061a3ce45a48f971b16089c2ac828893e712f46268a98872f1d0457f86d5073608641198b45044a1bec54c88890eea4aca0e3c4f1151a072c3a0912113e6292402b83d7038e0fc40799006838f1354278861f038e2aac890909d146601246ca850b095a0e5c06a81d313222e9c2fe439794662aac30f912106ea267c06b80950c4a26446c586bf0d6a11a455641c7a242427430f8ca107e228cc0248d950a1616e45548889038e0e8404a84bd1531071e84e8219072e3b4406a832903a2071c2434ca1a24242741ce839b012a03cc10c899114663b440ec81cd205927ce1f786d513e52bfe8f78aaa93e742741ce839b012a08645a28a9892db35c44429432839729bc4b3823f039613540209417154901061f184f309e209ac136928d0082422a0e5c9670e8229bc4b68cd104ca09b455689f3276e072c93a8aa9194220861b083e306da2e3c240812b104127ce55582ff15fe2d220e5ca6f12ce0994524826b047e22249db81cb1466349c8c7823683974edc10c83e3025e0f841408329039525b65528a6f12ce08fc57b8aa907c6327c5d18aad0f5e221c4f9955502d1259e53783e314122ab467b910d08760d841e488690f5e259c5538b53154a13cc038496794de28245568cf708760f8c5e18a7f082e2aa48868361258625b45528f4d12ce2aaa20bc3e314122ab467b910d08760d8496188031cca21a44358aa7082e25b6279896c99ef0f8c1b083c497c310ec1e68023171e0da46e94af9946609745244915910a367a2c0c7f10fea2a9c58d8aa485bf0b7c8b482cb02d115664cf86d51d42444c25684b114ba0e4c97783591466210408880bd235d083e553886f10cd064e1878558825b04b49c68aab025a1bb40c98a7f122a16020c9c12d08aa064a096c1930876083c55286ed133e2ab457c82cd025a2aac5bb8aa910d253fc5da87af0d423ae43b6818b0eea21344e182e7168504b60c98af9089e083c5528af9155a064c21d8c4d155221ac5eb869708a6038c018815b09aa189c096860895f3083c552819308762ab453f8967155621ac4348c4d082d259e4cf886b0d421a7c41acfc104251f6653f903d16563f044e14193841e2a9441a8aab0326259c44087d915522b0e3c2920515f221324b3c20f154a20d45558aad12ce3a5452e4967829e267c81d80ed1c9e29fc4e186a129fd20d64d8938d155a083c5528a6f189a2aa47bc8cfc8b033a4c52e4213a07a270a0c9c193041e084c5f085a5279a1ada109c7af0d2e1f6441a41938dda007c4b38192841f2b0c3f486ed1612083c1098f190b012b0e38186ed0e82007c5568cf708762b0c55588690f5e34a453f8ced14de4a946694ac3955a1bb400f8d011a1e29bc6948ac29a1f007c8e24d01803e343c8e28a6e99ef33dc5378d011a1f0f641eb83d51466292452e823102a534065568cf714de3474561ca7f15861bb4500823f1cc616044224ac395862ab267bc6ed003e0dac13583c5238a2aac67b8cfd9a3a29fa67bc0ed07c62972679c61f0eae2a32676c35508820c0c4cf8d7d0d421a7c88b8985113d337655380851d4133464bf8cd099b340ec1148289134a21d49864cd19aee2aac66c826519a229fc48a8a5d08b60bfc71b929315322a9c8e08aa899b3334453f8d7714122aac0768a5c99a356441b491690fe6033e0678014999f4bf43034ccd8d1a21041a9897318633e742f446258c4a30c2662ca6f19830da45844c6ba2c247ca07ccc6b01f132b66358ad8994b50746b74c4186d23102182d4c320f21ddc63d874f101e3fbc50683051da5328621d8e6499070c940ec8af38b4a005241ac867155920be79a9001022209ba3a9c34d222d1cf698786db1ce2314c5a98d7f0386271a2acc3070ab104665f88d1d105e20d4194834714921cf411482810dca08fc3b580a508360dbc252872e814b0b2c16280a5002a14f490381188dc30b2c16281b126aa0054537853d240e04644e245598ea21d4c37085590b122bcc29a415788a2055a62bc43b08aa2eec53f4be9868e2e7e1f7848297031e3c16c455f9006267c5538bdf0ef235ec62b9285101a067c171855f1165154e54c8b451519151e423899f1b1611a2270c36109c220ec2fb812306da08fc6eb8bd908762ab443586970c1e4a0c26a870f1549138617f8a990c2a138417f8afe89c3179c06b93c285ff32841f183611dba29242708a8d276e086417f807b278601ac17b823301ae151c04a42ff860629242708a8d00924edc10c8283061a3b441d2855300f20bfc10c899f046e07bc5c0884d16860b8c5f44b8185ca1e145c0430d8c46385418644e187c6)) (q (ReplayFast.packedGroup 6 0x221422a885b10b2366c34582f10e4500b601d8aab0e0600d409984f704022a640168aa7189a53c45544201826612f430f86d314fe00d452e899f168a08ac11181ad11462294346864d0bc906b63698b45045212f40d6804b07be40c464789da835b1b4c5a282230456315425e861f0a1a14242b084d711560afc33989db0bd1067625e861f0da616e45a29205045208ac11189370a1a1d7432692f4826706b454c819d154e2a343698a7f00762aac01a8a5d038e2ab40028f0519de2cac0a781330b9e0d24554892d11121e5426e8ce30101071e4428f551e7a4cea099cd0b19de2cac0a7813317ad06b60ce8aa7151a1b4c01a8a5d14fe0d3c01d8aab271a31345568aa900661ee431381ad1a462ddc43391f30446110422184450d3e2c420cec19d0da600ec555803514ba31340e38aa883971b4c0e3c7b1060906b601a8a5d07aa0f741ef8af914dd06763a0803514ba29fc1a78703293a2a643a0803514ba29fc1a7899f0b9e17440ce8aad00722aa411287b11d3e088c56b94f4833b1f0c36d88410e1235fc6778b2b029e04ce58194f6807700d452e8c4b060600d452e899f158600ec5568e4f029e475c81d89c305b21a845f19171127a21ac537843b037e0da409986cd0b7645b4519813b09fa01245e98dbf1491063618589c682e31e0439d41338c4630ca01dcac3007501de2238bc880830bac483893b0862018c0cd8197026500ee01c8aa8806b01dc5558035155200ec5618aa4806b00ec552804114de00d45538039155a2f8c0a781c714fe0d8c0b88ffd06861d946b6417180722ab403b8aab00820c5c5378be300762a940a781c714fe05c44018035154e063437586ed033a072c16281f7012a2a646c581ad109d07de1b183a1073a0fbc11b41cb9eb21dbc0ba8aee833b1bb437587690b3a166c0ce8f5882e300d455381571a3a467456e82cb014a3c2c0bd81710dd63a8a0e3c03b154a01dc555899f106906b663682eb133e35b436894fb1a76270c1af819b032e24ec099c5eb097a103a01dc035154e00ec55487d7035a56d4443862124be3c2a01dc077155642ec4018035154e1b9403b8aab06060104537899f0bb206b458487e9069642741b1848d1a9a29fc38c803b25de3e442788a8d146608fc62b83b31c6e044434b816911820e4c5fa8d5d108204cc52481f7050506b601a8aa70dca1c0c03b8aab008229bc5568ced031b35b453f404180ee2aac0c68041155206b417f8265082d06b603b818d19a22ab40208aa9155644dc01a8aa7133e2a646c5861525ba0fcc0e54041831a334455683a500ee2aac01a8aa706ea2e8417f84e11cde151c34b889b12ce18bc0208606831b01dc55583a5006a2a9c4cf8967031a2ab4846845b17b20db40b2812b146629fc3f786231f8214144a3869702d20bec13089a105fe362a0c6c07715562a940a7899f02ca1f6203bc035154e3d34554818d155a01dc20b823f15e2379c5524077831a319401a8aa71e9a2aa40d681c70dca03dc5d7865b14de2ab41008a8d1a6e16e4350869f0d9e35b453f807720de0d5422087af06fa1db446a82af081203bc0cb8f3507b2141a100c6e5192213ac60481cb97fa29fa0e3c035154e063453781ad0dca2ab44228a4907ae0d8c1b38713181229fa0d6ca6f031a2ab401a8aa71e9a2aa455287b9035a341c52441ad835a035c1f78035154e3d34554818d155a2a943dc8a6f18ca267c369807700620d8c5ff8a990432379c37d8b450eea2a3442f80190cb628cc1008fe91ce220c20d6c3ef006a2a9c7a68aa9031a2ab455287b9073a0d8c03b418d98ca00d4553938d1ae2221454c8b350cb621640c581ad0eea4f0c0568a6f097e12dc25e8a8d00762a945a186d3043245541d1818d07de29220e0c7831ddd00d601a8aab038e072c1ba8039155a2f8c1808741133e2d246558f970cee0b9c14488b310de2b6a01cc887007244040b44039910e449c01c4035838e072c3a081c114fe00d41cb8a4907ae0ec414d8dab1e690a6e4448aad05362c7c6b28b3a87631a5c6be8aad053605a21cbc88913d50c5e30f862318510706444885b189a07020e3caa903961d041ba839715520c5c0e38741155a05a4442885910f621dc3ba845f0f5e005465c8a8d15ca061a0e3c03503960e941ba899f15560c0c3bc81c710962ab432d8d8b02d24bec6bd86070c1e28cc313810f178e2a345ca8cb9196e29fc3da87b705c60d5438c87170762070c1af43179552072c1d28375133e1564555831706061de40e3823f10962ab433b86751af62bdc552803b04c62a34524878d19720b6445987b5112e2eea2accaa903961d041ba829b072f2f7c73282570876381c507429b81362ab422e829a862f2aa401a81cb074a1d041ba8aab0ef2212c6c58671038e2ab418b8aa516322c6c62c8dd90b062cf466e431780761fd4979872f07de1c720e3c74104ae157a01ac0351556071c55683010e8213540e5899f197e2a9427884eb213a2a3479c8b4915fe32ac7cb8d8b0cee0fbc1738a490512087c2ac4035806a0e5c2288a7f064a0c5c21d8c650e82071c556809f09aa072c4348b5317be2a9444484eb151a37543998a4907ae2e0c4f98d94872f1d040e38aad006a072c1ba85810aba22245548bdf1c0e0e5a2c0c33b067e13945548257141d157604d943310b50e5e56d8a0e838f) (q (ReplayFast.packedGroup 6 0x393c3a0899f05da0c9c16c8b65122e09cc1be8513113e15fc5e090a90876112c78581dd071e076c1148223021e09541df4273806a297403e8aab060600b4552807f01da29fc372814102322aa43eb876b155a226c9a38a49041f08a47de41f3838e00b4552807f006a297403e8aab0606073c0768a7f0282046455487d71c9e2ab4372899f25ba212c42784b30eea0bac3b5876d05b20b341be80a5138a1d4c53741c780fa475c555411980fa2aac7e2802d154a046455686a100fa2aac01a8a5d03fa44dc72780ed14fe267c16c837d1f9a29bc0a4916d14923364519411980fa2aac01a8a5d060600b4552807f039e07f47278aad01da29fc4cf88670f0204645f1917114de3e543668bf502920bb44048a49114e2d947a18cd90099046603e8aab005a2a9403f81cf155a1e0401a8a5d03fa393c4cf811908f60b6433a86c48283115471b4119955a44dc2f940a384e6219a03fc07f03b2027434b807d15560c0c0168aa5006a29744cf80ed14fe04649ce8229154e1b940a08aad23ae3ef481d8e4f10ce028c19387af0f7e240c1988281047e3e440bd41418d6a01fa08cc07f1492046435a8aac823300d452e807d155603b453f807f03b206c404e8697005a2a944cf91d72076393c43380a305121ebc3df820f15521ccc8f3817a80ff1a5c03f8aad0d6e15fc051c02d154a01f4555803514ba267c4358867061e03b481d91d71c9e29fc19382d912d20df45f18a6f029245b45248a33273a33643e8407f80fa2aac01a8a5d01da00b4552816908ba0bec03e8aab006a29744cf8a7f094e2aa43c2838500fe2a9c66e939d1be2232c3da81f280ff1b9416580131a52554c084841c80fb00b4552814105fe01f404f8e9c80fb00b4552814105fe00d452e807d1552222403f8aa70daa028c35b87e30232292411491130eea23a4626855282330d1c3998e5a814722240a080a3068e3d8a051c03514ba2924698911280ff01f45548889005a2a940a082ff006a297437287d70f2a226c874807f205e167452480051e160f7453f8453023101f60168aa502820bfc556803514ba071c5248dd320f22a9c37280a30d6e13cc2d294931b8201f2051c02d154a00d452e81c7149241e455386e502820bfc55688031ba6027422981d3039a075c254911102f62714051828309e21cac1fb8c1f0e7d071e401802d154a050417f8aad038e00d452e83170f5e2f7c37281cb14de0d341ea8d7d14fe00ec68e8293013a073414a817a852700b455286e510061adc946814713ca524c5468cc70526390c5fa4317805a2a940a082ff155a071c433429589e21cbc8f3829520050bfe8858168840306541c4414d88f6278c3664141805a2a9414d8aad038e05345378d7d14fe05045538ce110d62aa421d8c4d0401053601a8a5d005a2a940e7829b155a071c423899f029a29240028a7f22da0bfc4018c4d153214946d3883f06a6257477c85e285ff00b455280350536071c556814d000a29fc5548ce119822a9a141c48509022224272414d805a2a9426c8265151a21ac17f8be100aa05347ae41c78d2e071c0168aa5006a29741ea83dd07be29bc5248a3304ca048c97092a50c1d071e0168aa50d2e0a6c556803514ba0a0c3ab8a8d062e29bc7af805505fe2924002822914fe071c626822485ff00b455281cb07d20994553930b05fd0c5e01a8a5d005a2a9434b829b155a1a7c350834d062e29fc184844114023cd488b827706fa0dcc46a8b6506cf26340774317805a2a9434b829b05061d5c5468aad0282313455382ff97be2fb45544283805a2a9434b81cf05362ab434f86a115320a0c5538a99006a29740168aa5133e1b5417f8317149229bc1a6911710820df438a822300de2d14292870515190c5e01a8a5d005a2a944cf86d505fe29240a484d914fe2a347c089db1e090bfe36a822925aa1bf496b932b1be228644b9429b910a442c5e690fc85071a5c0168aa5006a297414d8aad0506071c5378a7f03960c2214dc8851a210a0e01a8a5d069a00b455286e50e821a5c55681410d4229fc2208c09222e1354275889f0c262a320e7c61519e62a620e5c6e504ca398c8868dcd004603ec095929f1f21071e0168aa50d2e33140a0c02d154a00d452e834d07aa00ec0a084f309e205ea0a0c3d50dca181c307810f077e08fc397872b0282073c090841b083a0b143ad876710be2c5c6cd93510c5d05ee68e836f083610640bd82cb1e1500ee372843b02ae300c731402d806a29744cf802d03962a6430a803b087611542278157155a29bc2bf834d07aa0ebc127825117561a844188a192472154201dc03b1556072c54c802d07f21c0c01a8a5d133e0a0c55481c7154e1b6c3d88ba305362ab467094ab029e1a8418589c7069a0bc641888408537221443c955b02d20c7c42d8d351669071e0e58283155200ec555803514ba071c5568d0b155a2aa434b87b9153218544cf819d17ae2a3426a86070c1e18ac0878a330a4a0f7c09b86bd0d7e257472f880c850700ec55581cb005a08068c78889166a216c7a68bbd0672447a0e5c03b15561c0c0e580e309ee00b46268aa902662ab43dc803514ba2ddc43381c30d3e08041a6844706e62d5c3698f450e11098638587110dba1372100c3f914de271c6e0830b16f9072e01a8a5d00762aac6268aa903962a9a099cc4d271a) (ReplayFast.packedGroup 6 0x2b9417f8a591f9e32e241ac37507be446c0768a3a8a4f1cc4293482b8dd209ac9be482984c64852190c5f706420db23eac3550fa90cce4a7833280bf018402f420b8e82082a000c35100011e0e2788782902320f47e5480d8b9a3cb2041c6270105149e7d08526901301d488f452f852614ba349c843073918c631886928d6f18c435b468f8c621a3a32bc631255904263188108805b195c01646538ca600b23fed437005906060c0802c82ef05dc01646478c8e00b22a2c545005919fe33f802c8d071a0c01646878d0e00b2325c64b005905e60bc802c82ff05fc01646818d0200b229fc53f00591a16342802c8d5b1ab401645498a9200b2354c6a9005914ee29d802c8a97152c01645438a8600b23ecc6e7003e13c480c47d5907e253202fc05f137d1f0e5ac88d08f7f200ca6c424580160912000c00112891ec632e8e228f37281463f475387aa1d4a14ac6e705290be631882f88f071bac58e4779a15a2722244c5d909111dbe33390768ed3211ca9e4505a3ae2312041c0830a09167e318859e8ecf10a43cd4765977e3d223afc85517111d6e1fc91da8a4f1c1429346ab8e621aaa08fc3eb023d19962e686648c4b0f8431242bf804e0afa397c3e70fa90cf639b833c85171cd4145472b805625ca391c029127d15f622b90c486d70dac2be41f387ce07ca38cc6eb18311c5e3168bf88e271b9c7c84595910e1652388c36306850ef631383bc8dff0f8c84546e187ca2fda36ec88524911afe4218f648d7b1b94731456b8ad62662359c3ef1869196632e8dc68cab1b948b143ed8dca565a1e5c3ed0795029616680a48c9f1a2485246218dd246fa14ec039053917163f185c48797048c1e546139a6e2fd433b867503fa1e048b885128c0b193c01645f38caa00b21e5c26524b60f2c42180fb09e23e44641860e8bc7196401645c58e662f441d8c8431bc909b642186e904da0ec22d8d20315790cfe19f88328b37040c232431b863603522c1c3d914690f161e283e307d20012153c2a707ea01522c0cc6908ae20422bec12b180d15c63308a648abb025456c8f0d0bf5128e1278e1d17a6163c3e944658bf217f43138f7a86370334422430d82da1902163cab31de629da0b2c0910c1d031e55c8abd15423c8463d406d88ca0da4063806d079a0c6c20c406d818e032c04f846506d201b4620831b063e0b1c8b481292592370430084a31a860c340b28b4906d2221c611936d09dd032e04f917d063e3102063c36900da119406580c70832085442242719a861d44526911314c1031e06384188197032c0b4836908ca0f34132806d005a45a40aa855d1565032e1b48465079a01b40169145108a084420d82710dce032c253936d278637ec27745158ae214542e240c788360b4403a80c68abf01b40168aa11b16424a2aec7af18d514be3b680a50ed511863e98217869225aa093c2cb08c2049a061c0c30a6614bc10b42bd857a3d622accac10ab2313455f4559947a45b453c93ff2722299c4018a3d15820fe44d985d9069a156432d86811b3600b416b815b15764da43bb86d51eb612b437d91290446035c1c488410baa205c1c984391212246c4dc84371a6e018c26045598c52412c2fa80ff095a46ec9b445538d361974681427984f220aa17fc2ff0535151e34f89848a4b22542704017802e2a4a284c06d0059141684e857d09c6286c5a74395872a16c2270c9f10cbe1902254c6071436183223dc751139e1d3a233c84315a5081e1038c7085870b0c15b445f85d24bb420e44179086105a221ce131b3510c62bd856d0edd07b60e481ec882f1bac3af8175083d1026299852f10150ec63738129079903e66cd80f8871f08a48898da7070e066c4dd438586c20f2460b9196862f0b648e443039b320bb2149c6ed113909ce12981f90016325a112c3691b821ba43738e7302524a0c1e641f386c2493473f41cf976a0d5405f800708cd071e1b6846d02461acc94b417b907643ea096c2b901dd04662f285eb1076174407588c9065a0b9c17586fe80ff003445f407d90be2fc41628d9a806b0d4c1ed402d806a29740168aa500fa2aac03f80ed14fe0464553812d155a33d422a888115521ebc3bc81fd1972089466e86d5116104b603e8aab02322a9c01a8a5d060600b455280ed14fe05ec3a9812c82f701f4555802d154a00d452e81191c9e267c55383011e620b640768a7f01462f8c096ca6f02924e7452440a381461a7c1be4119806a297403e8aab005a2a9403f81cf01da29fc4cf87410dca05045568e4f02322aa43eb81c704e62134216832705b225a4096828303e60df4289889f0ffa15fc5e0812f08760e940bd81dd10520a541fb41f3805a2a9403f803514ba01f4555830301da29fc0a081191552267c0e38e4f155a09cc426842d05da2d5c0f9867101161e0435d889b151a1d4c5378b7102923d9c52442838d4248ac433412d933e071c03e8aab060600b4552807f039e00d452e80ed14fe05047278aad04e6213421682d903e6362c096811915521f5c372874100261dac3b680a50dc22714537834d222e0df444f857f178210ec785817b03ba076c252810f187a1cba139c07d006a2974555903b006a297403e8aab060600b4552807f039e03b453f8141155a1b9408c8aa90fae1dd43b581f31b1604b43b686e1014a004c4248671038e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c35085a9036e307453b903b1096393c5a4877513863ff46058a70836f0a340f5865b1dce0d1c21d8479036e2f6c6088c60836f29dc6a4886882bf0074a6483cf1dce0d1c30f8a5507be263c240848b0876222453b8bb525ba21a407691d72076212c7278b490a261ebc534877513860bec149845314e24a343998b8c82a304840f482cf02be1ab40ed413f8f721c244208d0b0b9e17442c686a1063d007612d8da9051a05449c88ee700a21c143158a710f724b3c369801d036e12b438484d5027e148a0dbc25b02a20a347738705259e06dc1958a6c836f0a34773870514e2096c6d486d3131e295430a81b70dfa48143398383044621cc4dd413f89d2171a00ec25b02a20a3477387051b52007453893910c560144273829b0a463ec42cb8609027e44a4a638827036e196c302429b84b605441468ee70e0a4b3c256829b0657056c9cf429b851a00740f5815127223b9c3828a7104b636a43dc829b00f60b5c2bf86d309ee263ca6384d1036e19342468fb70e110a6e273809f051a18ac77380510b7a3a2c29194c7189e15dc41388710c09007612d815105364b3c4f5828d1dce01441e7862b19aa058400e832b20ce366c8ba843b09850cae1958a208987096c6d48151272227c4146401d879e0a3477380510c56058466a825b02a20a6c96789eb1b524e44261807b22ea10ec00e89f182b639944ff401d803a1342261c4c909860cac04849eb851a3b9c3828151051a3b9c38b825b1b524e4402883cf14e24b3c81a8bd70d0e135431581611c8e00b46278fb10a4527262a4876a85370a343828ee684b73b9c146825b079e1cdc09e8051068e0ab41028a5523ca25e4ab0829a84b704f439b83470646096c3f0828a85370a6c09e8051068e1cdc15682050432318c2e0828b14e24fbc53b8b43010a2fc40768a6893731cdc1a3809f0b82483c12d429b827a01441a38737055a08144019033183a122c04093ef03d21f8a0a8c28d1dce01441e7829b068e1cdc09e888702a230ac1568ec3040a55848cf429b8a120a6c4dc45858cc234fc6d4429b851a16140f581dd1b523b9c27b8a55139229b49c689ff2a620a6c237c88508de0cec22e9138853714244c7829b14e2275666f9205044608ac4e7ca0d05f9272628486150cba1b2434b81b7053629c22c2c5090b0a035c4e48285298d272677383cf08de0cec4dfc45d090126e66d48e0f14ed161677383cf247d06de369828d0c563b9c02884f7131e29541e7861529862c144dc81b70d9e16a42c285b7137e03a41c189b700ce1bf4402892d096e13745ea49bf8bce17ac2e684ad0a12148c7059390836f185414683cf03ba06dc0b080d70bce173c2e68509272212cc18f8bd69373185436481dd02c2035c2f385cd1a16417a4cfc889068e44143cf8bda933305e4016498d8c4e419c97784eb0eae014c29185730b2e171a4c2c74112e6299c9b48cdf095a086489e93b70c4e2d7c8c4875692e74cdc670496d86ea0f743fc4967906a212c532494f94ee01b454343c7a8fa0f1a4a6c23f19ed0f1ea9f83c6928f06043294945802a1f8c7f9493f8dce2f12011c265004512962528bb6867f1a5c32940cf88da033a154c6970d5a21c436287e30b520cfa153c347054e0aa249ec2af23390b0e18382c2917f1a1c45f4937a83a2272484c5bb0d8923a634d846891a314b430248c5834e195c11988bf8d0a01ea45cc1090cae03ca44ecf591ac6081a1a1c6111eb9026e04d82070685220e1be89310daa2ca464b8497197d0af642f836306ca211434386850dce01ec0c095a3057a03cc9698871132121f6437886890f71bdc439c68d0bd121c635686a90029214644488de8fe71b5415a8223049e080a3f8c67321b91b6e37383e702522642298d10d261112e6314860f1de213c425c446b8c0a508401642418482345ca3c8652844b370411286e904da1b9c35481811405029e2988039001a1b6c23580a7064633da3e2c0db0e55029e3e2846b014d1f16235927d0136027c3ba936d0fe250bc50483e313521bac57d46db8072003436d936d02d2251c5ec812b0fdd1b6e0b48d768b6b0f941b0885f28a60e74a748231046a366c2da43fda2ca0ff2236c46d0fe625fc36d47219c922a7a298c00d06c214c40678bcf08d914c6298887110e611b436dc4f300e2183a1f3c3e708cd14c60068361019f25fc85a888123fa033a201d2ab14750c7e26e82db924e24b421c824d06910ace30f85b917ea18cc36742699c1e14220ffc88304d235da0e2c65d19c9032e36d87c516d9030e2b8884a80231bac255400d8072298c284800d1c1e2992006c8850022003452b845510f221ec2d280c3138a032c0e98014818721f4008c885069600444288dbb0832106c43c887b063e074c5794011910a00446cf8a60802335dc442845b10f216943d78697074a20fc41e834b131614243bb875119ce1bec15781ff05b614c429980c318ee18fc52b835d0e42100c15983db03320dcc0e281b1021e22e2006c509110a262c43e845b002221e4530940d1fda1ebc7508f5b10821d4467385cd0baa0ad400689231972319a43ec8031316142452a885100222984a068fed1d4221042e682ff14be3f3ca518af71972387402f82fc802322142848f0f0022296c92a8b3e90a311548c08dbb110a3d544018509281a3fb442085cd14b6) (ReplayFast.packedGroup 6 0x34f444581dd0fc61ccc41993470b520b3c36786cd0cb61a5c302413d84c2532400e83d50c3e3b9c006808b14ca04f41e78329068e36a444585b9090a20540ee88490d9d076e0ed876a84c33b9c07a870505190466130832f298e04f400e83d5011629942158ee701ea262c07f828d025e1854338828b299212f4672883b29f60462145c28b013a26e2197c01d07aa0034533844104c20a3477380f50e6600741ea800d14ce21ac34b8629023909866d4801d07aa022c532800d14ce262c7e685471af9022e09e801d07aa0034533828d074e36a4045826115b6056c7ee426194ce211c197890b1f9a2f8c89b833681173b9c14680f50e0a00741ea8ee7051a04f4a638615074e36a40068a67108e03d4381812f04ee53242dc808b0f5e3f74372826108fe1c92197c43300c210d2045cadb289e204c2198907121a242c49288a91202012c197850d0a16022c25743a781fe37ba07ac01d07aa00345338a5f01ea36a47f283a71bcd03d600e83d5001a299c52f80f513fe4d841d38ba281eb00741ea800d14ce04f4401898b01fe03d4a6386151bde29942f0867118da34ec0a78be30f220d7c14482c18856010207ac01d07aa0034533813d051a262c07f812f01ea313453282cf0bc234ec0a78be306be13ec16087af23e60e9e1d3886889f7212c5a1867705ce144a160c98b025e21243c882c105121a5c0c5842b0c52295c75c84fb0dd627ba27dc76b2b06076e2a1807a827b00741ea898b001a299c0ed813d09f6297c7f287cf0f9a313453285e1109a213c5f1879116b513ee09e81db1dce00741ea800d14ce0a3413b8705299216f46d484fb1fb916f600e83d51dce0a3407f813d0e0a1ebc428934714ca32ac67d89fe8b0b21344278be30f2219dc4e144fb82b6130e4c58a650f0a0e0a09ec1db003a0f540068a6701fe04f4532885f1b0a1a0209ec01d07aa0034533898b051a04bc426884f10d2219c5f185670cee111c35c87910a2503d67738347051a187ca648737027a19f47648205012203d4a1f41db803a0f5427d8da9298e3b9c0068a67051a16140ed87af1fba3f943828b8d08ff135466541db88fe00741ea81db14ca003453384fb1b522b6c52b80ff051a36142de84c302f21a1c32980f10d2e33844ff44c380f600741ea8ee7001a299c1e784c288ff00741ea84fb03b629942c2847e8b7b1a1442f447f879e3b9c14680ff003a0f54a63861510b211fc0ee8da90b7a53242dc8ca28b7b014438282ab14be4954640458589f6531c130c01d1b523b9c1ea800d14ce3f34146812f04ee185489b8be306e602344538b571206012c2c28a5f1fca21a448283a704c116167738735197a532227dd4c7003a0f5407f8def229629920edd14b298d03fe773801d07aa0034533828d03b613a4532898b079e0d1c1f694c90eea04bc13b861f059e212c42691d718da196c33b94c709f612b425880ff15de27fc7cb82e70e460bb400388b70dc503fe07f85fc89f71be438086d905ce1c8a08ec11d2282182a274c34717b622243cf43ed80a21cdc8f282f705590b2600a82c907d908f60f5868701e1076e00e8ee707aa003411e81db0e0a43620edc23d1b52076c4ff8ee7003a0f540068a671cca0e9c3828de714bd134612b8a5683b708f4773801d07aa2b8c0f58717298e076c268868701e2295a268cee7001a299c00e8adb0e0a3f920edc00d14ce209c0ed40f182f234840d780f10a9600b211ec3cf1dce09dc00e83d5131604bc0068a671b525324268877519723f740cc861f0b722f8c43589d702b6228ca63804b04791346a64801d07aa262c773800d14ce36a43ba827707062992261c869087645d21c1c5b9197220543e08d3f0cee19d449082e310990e0609091f0865716e444588150652122a0edc70514bd064e2a4860482bf05e4329401d82be36a40c99391003a532452a83df131e3b9c13b83cf0332076c53b886b0f0a475c81d8e4f0d42275c1444199887606620edc01d2992057c6d48a550b72187c0c9939107be0a3477382771cca2f744ff886b0d42056ca6384bd0a1a21a402587c1164106662dc861f036e34dc5fa81dd033206d42408329102a204c3c487870f8205320dbc6a10d3e2194409944f20da2e6c199419382be36a400e94c914aa263c1e78509032629dc442865914da3c3c5a589ff10b6498463d8cdf1be210ec22a84bb09620e041118377159e29a20c9c5090b0a057e0af803914f1057e00e94c9051a0f3c77383470c3e29541ef81b709f629dc0768a69059e0cac240815f08a64e3c0c981db02f2287a195ca5507be0a341e78ee7068e0074a64861f036e13ec53b82cf03d207ac0ed8ffd03262d22167c69b0cc21ca20edc01d29920a341e78ee7068e29540db84fb14ee0cac30f83df1c9e475c4c7903b05b2237496f900b059e076c5d5432b94aa1dd4577884d13fe0e047cb4193851a0f3c7738347036e13ec53b866123ae263c52a903b1c9e0a2448780ed0f5e3ff4434886713fe3e4c0e1819308950b3e00e94c9051a0f3c773834714aa06dc27d8a7701da29a430f83df1c9e475c4c7903b05b2237496f900b03b61b342d488330e6629c46bf89ff17e20b14165807b053721c412dc5430c09076e4c786970d4218144e1934714e106de00e94c9051a0f3c77383470c3e29544c7865b02be07740f4900b0d92)) (q (ReplayFast.packedGroup 6 0x2d441bf4637953e266c54e872113a918ce31986390c6e4c6c00084e08dbf33a436f884092ef37e44bb417b857e05ec1c5410d90820d341a99531021a29c256fcd210462329256cc6e50d33482c422463f8d3218fa267cbc727be568c2674ad7950a3bcc5584ad5847e273a569c85b06c621645ed93d9034e2272567c7f10f8916ee32e80a18d36173496e882d0142179431e87812142124457a459195ce16ea230c59108c128963698e7126562ab41b98a250aa12b2e51986530d0e01ea561c61514d92ab6369814f26562104555c71506f928961158a25006919be122821f168900de41f9149006d028633780a09553235445ac5cd11692a9e9ad8d8493df185454e437f93de37c436a932b06fd2a96537832110e10dfe346884106a61cac2f4837f265124962e885cf05121474492868d168a09123cfc6d50f3d22d62f388b521252a6636292dd0999242632e86150cb22422136c3610db621141368870951b39bc7d0869094ff20c471d4a6f8bee048c11f8bef0c1d27be64c89ee94bb3cd40e7810f025e264236dc36506c21b6c4224a4990b62c9445f4a338d0a096a510c867075306746f386d30d421a7c434813f07520c2c1a789c68053407c6c240278056009c01491a91315287e5cc898a9437216c3438e28941f31ec769957c9407224453049ff86a61cac61849f38452173436a8f2506a20d4c6f886fd0cd21caa4f8c669138227be6f882888cd31734334913a8f331dd45ed86fb0df2062c3cc49eba22e227a4eec6d51539275e540830914bd06360e1818c939f13ac72a42f1950a26ac53a959506aa40ac178437b8dca0dea25fc37d06be0b644dd84bf240907ee0fd825285874cac16149c990823f545a249c18b9a12fc82041db95c6076a16ac3af10820b547d982770e7d085e10b87d0937315d442049a78cd2437247aca93153e186455b86d511e925fe37d8b45002d23d62838841002e2d141bf8fae8a0f1bec11582230a0e0b0c5488c5515390b0e6708e650f6634e40e182c28a0f037c54f447b94d629d45398c7d14d911b64cb941d219909ee583850684f309e413d8bbb0a1610fc58184de806b0d4401a4087810e1edc23d41df869e205c44a88f503be0bb2067c0cf12fe11b407d888109e24b2c30742fd84460bf24c0c6631991251e4ea8a8e863f0d3467488410baa09be18f826e8a771e1c64a405396be1d5c2758fa1257a04ac6698c790d6e04a40298e88892f152c29d407d90d6219c21d87af00f9002600484971039024e4d880931089243e447846a9203027c35b48dda922217a454c8a90ca618143148ef11ffd21ce2a1802d08eb11d40bf8ffc902717d426284c910263bc443948cf8bfa223c01648b7911e46e43b848a993ba1812439c36f071a434442f48398bf2204e77891bb1a42201603a80f885870b0c59b479f8efe1e7a120c2410bf11fd6ac08ad48f9f292c4e78a4e848311ac12085f48f9b20fc321426f84de2f4a3cfc2270df51d5674793330741180e5e38ca9188d023e047860a8be346dc60085fc8a731e2c04a85f10c0614e238bc0550e720ab233ec6d30f762db2325cc4d0c964d246c28681195d192e6268ab7134e1e24657865b0d02192c33e8a830d730d3c1c4842513762cac837913706bd19f60da8ab7134e1dd442f81490cb61a046cd8a730d360b5c1a687870712219c40286cb0116065c16c41b5956e1dd41848a4d10be196c3408d9b21321a6c16b8867034a1e0440286cb036a192c1148b97138d192e34d8ab70f0e426443387c1100a06943658195036a553a31fc69d06f90e363d3838c8a8b1d5c97487f51381101641f84050c7d06960d2886a8a77131456544b9805a2c9c20e41d18d0246ec0bc89990b3a152c0ab8dbc834b2e4c340885f0d2e181432981a503a21a0432986051bbe223c59385f50bfa18a40ac8ef1233a3fe425c94aa83a31a0492991ba834b1a0442f86530c0a07448dd854b034a11920e8c75729550566340843b02b221ac34b86050ca607449c18ffe82b31a0442f815708a2216c239868110e21814329853b0a8a05e456f894702b21192304d0e10c0d17ce4f386fa8b8f1bb48fb45bd8eaa1d443e4853485470a8c152873700a9144684e907f012913ee42186ed0dd630e2261d42d08d60e8a257cfe7030111fe1d3801302ae00540bf8adc88eb05e421a8eb9030107660f483471072521c288857303b207442f94453a68e33ea1dbc26f06e6233c1db44358a961bac3b5401197aa387426a84d7072602d42a58acd002110ce3748d9c870307a41c0441f865e3d4c195432f90861bac0c0841e85930e9c2a19211005a18140e982c886570b149f881570c961072149c6730cde10dc196890a84c33874385870904a2260209ecfcd10ce1d1c434411980261b94149876b0a92152c0ab80ff9ce6005207ac7c116a9022e7e68be316aa219a00ec01d07aa046452b80f501fe0a34773813d08a6055c279808b068e1ccc3f188330b2e44ca045c32f003a0f5408c8a57027a055c13094c90c3e0034533808b14ca03d407f828d025e0f3c6d4832b059e47d41d3c6e50fd62722197c01d07aa046452b813d02ae03d413094c91dce0034533808b01fe09dc23c8475065e130c6d4432f8e66396209ec261299200741ea861f1dce0034533808b14ca03d407f828d025e0f3c09e84830902) (q (ReplayFast.packedGroup 6 0x4cac15c4341950a295c54087b90751051e3108e2d028e2f1c89082478a96178a103ca9f14da29f47bc8479153507460d781d1002d076e34d81d1a3b6219c3d7801a835f1d0404d83f90522034c20f40f790e2064c329817f0029034e737865d0d364b7405088b510ce235407a401b8e6a384200bc09b0c5e006c00b83ef01be517c34b869b01a61a1c34286b300f646544cb93df068208d44c8871681a72ebc06940df86c62ffc49b839c802f026c00d862f003a005ca2f86970d4211ec06f934916aa535c56d854e81bf181c23c84d5185d005e04d82070036282c50f862f07f20a4407b80170cb612242a981ae802f282c06980df0d2e005a07bca0b143e18bc07b865b0d0a12240d786971322181c5e384a50bc506be41d80170a0d03de5058a1f01be005c34b82470ca5005e00b80f7147223d430b89da81ef338469b875d146d037e07b88d10daa037a07bca9115d243aa068c3ef0dca03dc5d784350d0e4274a0f81da803706bc068801b07de026c317805503a21ce432386870d0a1acc03d89971b41191e61d80d288ef29f462a8a7a83a31b9407b8baf2b1a2114301909c835f034400d8741013606bc32d8baf03a106be0d78e6f17261a6c8c380a11afa34dc53541af94fa196453d40d180360fbc04d862f00aa0d8c5ff8adf073a50743d48add08ee056439c93ef0555006e04d8207083e006c343868515c601ec1a0952d01a2026c103801b0cb6107c31781af0aa71a5c2a946038a961e0c25545538c0e182c6138bc70bc506be3ad8e17145903463728845299e03444c888710c8e27e200dc09b040e107c00d81ae88f335f456d84410d2e29720f7ca55145629ac07390ea835f287c31780d30d2e1d6c0dc8a8514ae29f40ce8a7a81a718143298c2727f5006e42d809b040e107c6dd8a1f003a18bc13b87030dca2114a6784a910be46ec26a818b185e2db406681ef0036180c4c880d30d2e41f2069cb2b003a41bc665913706e62d942a882550846280440d8a2a819b1e7406980cd159600b40d788710ec21d6423c9130883f143c343868515c601ec16283412a5a107a287c85f237626642a585490ec20dbc0ab8418840f081c1488295a30e2e4a103c2071eea28e42a98a2e840f298c2a98a5882b31b94396884509e212a204dc09b0c223a344098159052a1a041038240852b0a5438d433f8c4628e20acc09b1d1a204c1c681590d02081c19f41598352074204dc1590136143c34088390c4e090241cc50f0d02026c0ac8813067f189c1c685f923b63bc419f48138c9e020c0d1450f8136143c38dc69b28bd143e04d815903a20e3639a86e50ec9074634d91da813707441f780311b9e02c45038363073a366c46e889d0136025476e8baf02124d24189cb9d0c0907460ac81d106261a0410343138c4e0a56327838d00ea1b041b7822f16be1d5c5e386971a35081e31388130bf10746103815f8d0207440af91ba840f05640d4cf0f0c4e20e442a869b00f9056613b820701c61b941898845069606a4221829502b21a0407186e51152119435685ff10e20a647679130888729d4542844103490a5600e8a1f21320a545348a55145616ac64781a50a3e08ac211850e852b007484c8fcd20560df41af869b143e35f452b8a2d14f616ac67885b905b226ec40a822b05c6143a0d4c20701c61b947878d2909e237b40d488550bda01f438c869702ae183c5e384428353081c07186e5062634a41fc88450696007450f885f23761dd438d890f213206a45158a6b034a1a6c5fa878103c2271a0d4d0990dca34a4278834b04ee3f3401d902b06fa1a6c43588670f5e1c4c14a8cc7047e06a41d985fd095a255c0888199145d255e2ba86f8921f0074381874114ea298c51c900100761d4c6c282170f5e2f040ee82948e37074445444658bea243c2fc4313840e038c02a83ef175e366c34586890682255c11a86b3055a17bc38d8dec840f081c189846528be1a5c34d87bf8d0222a2232c4650cb61a044488a911d5e28da232c27710be1dd43df8f3f29b206940db86cd0f5e4d2421d81dd052a11941b78f168f7f338434b869b11510c4e50f8a75156e298c51c8a9326aa37c43a981a50876110454283130cb61a04259869b06fa33c47a782d88627217c3ba8ddf1d4212b42fe8ef123fe0452103c20704ee0c4ca2f81a50d3606dc79f868111a10c4e1f78dcf0162281c1b18d9b113a026c0fb80951dba217c5d781090eea4d2458c87be840f0fbc53a81a50876110454280b1233a2b74103831302f92e0e54f861915251fe6a5e87f896fb28d45148b8514552dc63828a6a96db461c5c88a6c96b713445314b5994ea2adc5588c53149d2d5654f8a9b230e2dda268ca6109a229523a4c7490bd12cee2be8a4e966b297c52a92551fca1c2c5bb8d0b038629fa58ecb1d14e92ca625e8faf0e931d240708874817f3cd408880be964f2ba47d78a908d5f1abc5444b25908e038496b838905ce10da590ca9d14b60a449934b1f953a461c7324b1d94c62e145584b1b8daa3c1483c8a890292294a468cce12afa1a5c4684b1999c2399434b843b0c0a52cca484b1792e21792583d2d30bf12c0e84891ff01f64b0257fc30928ce41a466f4af988722bca57bc43915e62bd634e814b0d912bce466837d022e2eca573c70515212b9611f923693ab093c8e846398cd2) (ReplayFast.packedGroup 6 0x107c1fc801700420a44018815a8043185434d81d0802f005c76d8021006e037c53a8a39150a2d641aa8441200204e206fc021006e517c89b869b01be29cc5348e65141e24c429440df804200dc00b8edb28be1a8434d91371f9a0d2449c8a0f1506037c2208139834a11e201bc021002e00dc53a8a4f150a0d5422080051afa4f9c34d81db156100de00b8021006e04f4534813914da44dc595906f06e62d5c1be8a2b0c4629044c7816f0d36076c53887b90da62ddc6f3866f1f1e017c38a87f10a3d05be311886b0eb6076c2e6865d050a3a9420285e501b612541ed4139802e008401b807d80fa1a5c34d8681027104f600b8021006e04f476d8e6f1c96091c34d86a10d3e076c103816f20de3de45008f3506aa110456d81cf06fa292c12181110e2a26e2123c3711afa07448ed81db8dca211484e920b0a9613c439f893f0a3212a20e8c65d17c62aa4045413d802e008401b81a5088201f434b83ad0d3604e642f91bb0c0a152c2cd407da3b61b9456c884501061cfa01bcedb1b7600144c98a5714d2290c51690692002269489b8fcd06be01f41be4021802e00dc0108363027229d455b8a4f18a62ac409e81d1153d04f65278c5315620d8c0d2843b233a01ac06983a0827300841b18037002e04e409e8a9d01be07460be81a986c60af46ef836508da28741d0417d8b9a197482c413d9cca1ecc21d893d166d04e600b802106c600dc0d2843b233a01ac1d0810302721a5c34d868122de181209ccce101a6037e9a48d4329a9034e6008844808f293467087b32afa31ec3bb91370d3632e459e4021806e0fe400b8edb108e0fdc02389ab156e293c5319331004208a44fd4047802e00dc023809b94e651dc52a4047802e00dc1fc8edb008e39bc59081db01363f74a998a61264228fc7f68fcd0e9e1bec3a8879f043e228204dc2c3149a391451b4047802e00dc76d81a50876009c023868110be23443ba8ddf097229345308f851de232ca023c449088e1a6c50190991b0a3384045834d06be2d8c5268da709420e3a01bc047013600dc34d80d28167347406f4037802e026c09c8017013639bc76d8e4b006e29b452a8a2b1482039c6d3803b92ba20f43ae9112806f02cc02380170d360fdc76d80371452289c1a6822900764b545be40378166011c00b809b1cde1a6c34f86a107ee3b6c72586971f9a0dcc09e8e45166a00ec4c88037178e196c329413d808e005c04d8e6f0d421a6c1fb8edb1c9628fc1a68aad0076292a059c047002e026c34d83f714b6291c1a6803b203e2a6c4f38d048137011c34d815e808f005c02380b301a6026c09cca75149e2a7c5318e451471034e1b18a1b0a1e1a1c342807b058a35047ac847320f5026e023801701363b6c5368a551456290407382290c2e369c03789a5235220f43f3872a8137005c0238e6f01663b6c04d813d01a500ee76d86e50076056468e81391cda1fb414c887102fe091c739413d87ee3b6c72594ff10ce21ac68591370f5e10ec09c89cf166a292c11483d3146904e68d9831502fa117a069c50f0cb6340c52c8a2f1c8a291204dc8991c96296c5238a31181a0d344d2902b226e026c04540b3802e011c3a083f929fe21ac21d80df01a602cc54f40df86c62b746a0941d03ed02ce76d90991cde1e044358e4b01a629b452d8a47146230340458449069a269404dc35f00fb15d41c7404782be53fc03e8ae3082e00c400b81a90e7e038c3ec8d28802f026c00b804701be04e4a2f86970d3604f4a6b80b3269104f609c80df013639bca2f869b0d2e011c00b8b1f0166517c34f86a10d364d24a55816f15b614a45398931141d02ce5d7862113221a1c34280b30d6504e606f8047002e026c0e8813d14ea2a7c51c8a8508820f6434d869f02722ac436982f0827b005c06f81d1013639bc34d804709ee09dc09c8b730d421a7c09e848902de41bc1b98b6506ce3de42c1448994da29f47bc8a9a827b1a7c3508b731cde04f40b7906f06e60cdc5b288d9035e0d9e53887b90da60c168f981fb027d06be7bc8a011e6a0d54220836682df2dcc5348a2d15021ee459191f300be20c43f884be827b1a84103413981a2051c3f6887081bf011c1f7809b06c6037c1ce941d15ba10ec5c9841e808f005c04d8a1f02de04f4a2f8b5b0d2e1a8434f869b075206bc023945f0d364d246a1834115b604e41828a7087532c7c54f413d82de026c7378a1f07f20a4424486a10d3e04f40d7c01d14ea2adc5318a390daa0d3407388410ea601bc555413d813639bc0b783f90522122434f801709ee06bc1d48fdd14c229545f38a0f126204f21d4c09b1cde00740b783f90522122434b801709ee06bc50f8047269204e4161c7771be20b0a09cc3a9155d011e00e8e6f0e6a13ac4c8810f178e178c2968965008e55f451b8ae90271122650f801d03b629d455b8a6314720d3443680e710364004684861710ce0b9c3e4852a83b7287c00e884719c229cc51b8a61069a21b440d8d090c2e0b9c14989a0835f39bc069869b0cba33843c08665153105be04d8e6f003a287c0d78dbb002e076c3a081d10d2e1a8434f8207028e0d04252906f166a122419b8f8102c62364329949902dd129600e8a1f14ea298c55887531559122600e8a1f1b760d0434f86a120de2cd404688f709120ea456d8a70891321942b484110846)))) (q (q (ReplayFast.packedGroup 6 0x13dc0e58b7304ee0e940ba86a1048241bc1b98b65027a09f41a78aad04e228d213ecfe514be49541824271869e3e04073881b084614aa09eca3114b62a6c647813c84830d0453e41759cde44dc0e5886710d6342c7f2901f02ea14a451a834f01ce4cac38a8c5d0bd22044420416f83962dcc0db84d50c5e389c0e588671a1605bc7f283df146906de5eb8d8d153505be0e5886710d6342c7f2901f02ea28d454780e70d7243aa06fc36901be107a085c9c51de200da03ec07d02de042ca338005036b4e9466f410b84ee05bc00b81a50876008c895822f036e1a0446881b51e7d008e0d2843b002e09946e68023108603ec08592e70e261ebc6c287be83a30fec73240f981c606d431389b1221a03e427380750d8243e20b7c07d002e0e940d2913703a200149d28a43145a09044eb951702de342a120c0170dca2c248e284f104821d5c5af83c125cd09065218a7b0e7e46c46cb41d1834a10ec00b81cb01c606d61f486270e1a0a3c40286c082eb44dc1d281cb1502379c685830b02df1a844e3413da0de530c3698b771bce39c428f844516221e1c67f407d802e27147788e09006e04f403e87f8827b005c4e28ef1006e382403e8017089e0da420c82af027a4d241388b370c96503209ec5d9008e27146e086d10dd21b9c0c08a03112206d4889407d889e0fa40a4917509024d246cd8329008b38ac42f403786d227142278d1d1a82366c66091bb0bfa038c2628174802f005c0978037008a26ac53a8a85088201f400c8a930c3e21ac34d86a10d3e110ca6b8a9f039e12f41eb8a4f01a22ac45d7865b0d0e1a142f580d70d6503461aa86d319de21048aa85cf076d01f60228a75006e2a141aa8017003a4fd4531807d156e034454f81391afa1c1435084a481a3011401b844280fb00dc022801d14ea2a141aa801702b62a7c6be86a108f21292025cd7d0d4211e2022c037002e011400c804b00fa11ec89b945f163e2f8c7e686970a9e0dcc12b8f7916ae55bc55784d509be0d94307848d012101f60258017006e517c34d81d08097005c0228019006e04bc03e816f0d2244dc068898f14d229b4535906f165612f42dc837d06be1434451804b1f5209f43268fbe81a300dc0228017003205bc348913700fa04bc09e83d717c63f341af88a3009609047bc8adb0f5e0c54068832b8e7e2b6218ac489197a2a3a0b7d34501c605bc15ec73f241501f600b8045003200dc097807d0d2244dc15e898f14d229b4535906f165612f42dc837d06be1434451804b1f52193405685eb0d9e06544dd42bd803244dc097813d17c63f3415e837d04ee0ed432d809b132629f453d82f19f7e339410f8714857b44dc5f18fcd06fa0d7c1b988d511462d940d7804b048329f465e8a7a80fb01f40b7c0e315d62eba022c037002e00746dd8027008a517c34d81d1075218542688aff04ee05bc5398a691f020dfa0e8c6810c520902022c037003a009c02281d114d229545368f8120de2cac89b932b0aa2108c1158c8a83a3011400b812f006e00746dd8027108e074400293a527c2290c52b8311135a4b5496b8ef9143208f64208b290b95074601b801d1b76011409e827702df009c89b8fcd20560d7c1be8373120e23545b281af14ae0c440e88a7c827b1a6c5c98d7d0042461a04dc441039e2b6a022c15b002d00de00b8037008a2adc36a809b003242dc9ff8a9304322d1454f409b806e011455b86d514ea005c00e8a63069a026c54f8be3094a04e43829559149d04e630a89ab15260dfc9958df1193212f433988aa8137298c55b809b0d02217c3ba8139095a3a8209cc6811ea1026e34d834d0daa26ac09788670f923d6c42085d517c62be431482231a45011601b8017008a00641f8803106c642dc3488a93153e0e7410c84bd01ae45345a24045806e29d400b801d14c60d34022815f083e08f454f8a4f040e08a44ba8ab0808b1d040ad8a9f0c2a16ea01bc037002e04bc022809b00320fc41b190b727fe1a441ce821901ae337c5488a9d027a2d1204dc3f9003a04e459082bd02de026a15ec615003a280c010863914e504e600e802707f2176402382bd0d0223445398a61226e04e215ec01d1406426483c813914e5011601b801707ea011400c8363216e4ffc348839d04320a4406b8cdf048f2a444bf813d90763eba022c03707f2005c00e8027027a0114148824714e60b0c52a424787f2009c09e8045052205be30a8027226e3f345f1835f06920df4483893903a2283c530404587ea09dc0978681034a217c468843b0332377c25c8a910c5a17d402284c506de52ca09ec02707ea09dc097822f0d362e4c670819915cd00de00b8037027a05bc00e413d806e0fe400b816f004e04f452a824702be08f41038a6d14e20a1e3dc8a20848f1a6c5c9878102b62b0c536865d0e7505be74183b5216e2b8c035919d0e223d6421d8157118a2e4c1978f52827b005c01b83f9025e05bc0af823d040e009c89b8fcd17c604f41af837d0c2a2cd448381d0840f2b8c372885f074e1a14195807a83a30d349958715143221045928574827b009c09e416f804e0fe409790990042056c09eca4714b604e67e68847069a4d541148da706be26b40cd8907086e0b8c4dd8065050e20547c284ff0f85037e0be8290806f107c00b83f504ee04bc01b898f206a2e4c0cc8b70806f) (ReplayFast.packedGroup 6 0x1441fa812f02ba25640878ff9194e194c21f8697029904e64ed88411df22ca2070c12f002e2afc5338a79069a00744d9884701c2294c00282291b4e0e1c0cd815b15464d7432c89c125ae172a070c017157e299c53c834d003a056c551935d0cb21734142865d152e038457a829f025e26cc3828af312562ad2066c01714ce29e451e8139019a294c9c48e4502be2a8a066c139002e28f43118abf14ce29e41a6801d1366107c5448c8f019a2a8c09e8159028e06220acc0e70eba397a0a3c6e5028e1cd427586ad13c904f655189b312e22a5c4ed9030819b005c51e81390c461d0478a8681019a0e343de40cd8d02107c07184650dca22a442f91bb10e217fc422959f019a1fb46424139802e28f4533801d14f23dd4551813914a64e2409e862702b20f4455a413d8e7e038c3ec86e51a5104e600b8623069a2afc4d98277027213dc1c68ab503121b4c3ba885f0cb62bd414f831e8273188c2d58741069a26cc54b80e30b721c0c4c080df0eea1e2416c885f0cb6284457a829f0c7e25dc86d40df8b720d3465c88151bf2356c49040379ff62c42014d10d078d008e2878687040d005e00b8029004600dc9db81f32482086455b8a9f0daa2d141238a92806f00a400b8023006e45b4a3440378052005c011803704ee0e941e58138806f00a400b802304ee298c1d2815b039645b40918a9f15622a1463488270da621c4305860f0c561354595814f152630141118b44804700a401b8a4f1472005c01183e306c24edc06f8ab704324ca425693c301ae215c549813d266a520c4a6413da786035c4c68a9f050a09b436d845710e1037e00b8023276e090401bc01700464edc9e18029074a09dc1188037058604e201bc017027a008e014833f147226ac00b884714c60f7c0118a4f28d2001411489c5134a3bc401b8ab7266237c4994877d095a092441f835102de2a7c2fe80df045e1a020b7c3df0fe20dfa06fc9c502c6113c2fe82250cb61a6c67884090f9900de01d803723f1008e0148017074a09dc06f802302732adc9a48ab1266a08bca55912b029e0c2c0e1888303f22c42011c02901be2adc51c8a6307be005c26c813900462a7a06fc0291472298c1ef89ab002e072c55880f9153e037c5428c8f19de2cac51240f9839603e2014c029002e0694920816f276e08649e180d7040a091e08d8fa104f908163488cdf048e2a720d2c01700524edc10c816f060a0d840358045062a520c16981a5040a0f120d2c017060a0c5401483e3276e08dc57d82f3111a13b40d24315802e00a41b0830507c60c54135882b06d633dc1e4873f2a3e1fda18ac017060a00a49db823705e6223427981a5802e00a49db8305046e0bcc410843b06c20f8c43586970c1e0694064430582de005c01493c3276e08c416193b71a860864a8785b485a7337c54142c3a51e4a2404b826508764b4c60993de82df00a40b781f3802e4edc9e18361249a490457191bb03e601ac1438233142e15b4a2e428780d603cc11b86eb00f21dc4347854a84fb0c8416985f6836b06d48868e1e83e7005c92691bb15c64edc9e1921303e608c42b680f30dd645b4908416f802e00a49db816f048306dc120427182061a048dd424187c60d8412083851d2a0322120d3b72786038c3279363072906de1f18361036a4434446947d24e906d6372806b1ea61fd450e416f802e00a409ed3c3276e08c40e5921301ae0f8c1b0813d0afa0e5480f941d050a21c4565413d86c221143758d510e1901f68ca8afa808b113c20c4029808a00a400b807d000a0f2c9a48093824631a46c288711ebe04f203ec0450052005c03e916d036a519a03ec045002e00a41e5934900fa2a0c3bb8cb914f63f7c433407d805245b400b40458052005c8b6804500fa024c002413f8246439c1c08c6916cd024e1e5813d0d2e342c0498a9a827b048c7ae860f0c5613540db4093824631a419a83eb1a1621ac433843b0f5e48b438691cd1d82024c2a590e70f6101f60228017005245b44c98a5714fa01f409e8a810682342a09ec6e5024604f43d787eb0532361488686ad252a4b8209ecfa10e7e38f4617407d94fa264c1e58287150101160ad80288077113c4e283691a3a350420c82cb014a04fa014c07d002e00a402287f9000a009c01d844f06d22c8420c82af027a3f7459b8a60827b1fe4013884705862ba45268da719d608a441e895d0fce0a4a022c07d0052005c09e9349045e011489b94ab02de446c294893104fa283c0bac3df146d05be03e8e6f0052005c09e9349045e011489594ab226e2dcc120852902de24c413e404587d2113c4e28e0902f212048ba807b06521a14022413d84ee39bc1d28703029244dc09e906f16560df41af893104fa05bc0ba83df130628dc4f88a0e82df2cac89b906f06fa24c4013816f1f0209c41bf8a3684fb29845018a0e82df2a74a128d85141d04f688d8a8324d20b0c52b402980fa005c09e87f9000a009c01d844f138a0da468e8d410832330416580a5027e05f4014413f82fe05e40c0801515c601ec375876b0b4a28ca01dc7f9274a4f845218a2d14ae3424073803a827b005c03e80df02de13dc0e58b7304ee0e9489b813d223641bc595837316ca05d413e83df069e28d4369813e84fb297c92a813f03f6379a0baca3107be296a09ec01700fa39bc89b80df02de)) (q (ReplayFast.packedGroup 6 0x5c48a802e80632a6c95b8a34805f005c0068051007600c40178a4e80fb18544f9402f805e2ac2018c0510166005c006803b16e601f45a587750bb2350c28486fb22b2444c1158223149a00c43e74051802e01446bb888508b621e42d282ff122a1fec19d930680a3005c2848051001a29d41a6803b15621b4c05b8b3f153d02de028801d002e003453a803b156202cc55b89ab0a122d2c0998775150a1b4c1a688411eb61fcc91c90a30baa528c21c83ff112e18fc270840b084a1022059c0b3002d0146028803b00fb005c006850916e602cc05b8ac30c2a187c4f7834d164229f454d87211eb601f463d40b7802e02cc6a1800d0a1202dc2e68a19021902de54d87210c6e132c65c40b3910a021e7aa8f3d02d243f2028c017007601449c68b4b1bbe2214313864f011e1e9c0b4846f1d9602da03eca0d1be21fcc5bc4051802e14245b98b4b0eea003444280310bb2251c7994031910a32e466d803080770bfc00b40318d8e34da011c3f103d603f40b040178076005c55f802327864edc1f180d7043200c4551935d050a337c55d8051010e06243ba885f117e1a1c119828700f9021e1f18361036a06da028d213117e03e2018d3b704320f8c9e192410206337c55d84fb15c646ec6cd82ef05e63d4c4464023802e2afc01d8a7900a2294c1eb803115464d740438023156a0624369935704961dd46828abb10be1ebc403865b086a0a0484e82190dee1032011c087002e00c45518a7900a2294c1eb8abf007626cc0118019147a02cc55d93690daa337c74f8c99096e087c0d48a8906aa19248aa87150a3a254444b86171e521a9a059c03b00460064043805103b5008e043801700624d745518a7900a2294c1eb8abf007626cc4b88a972b123ea42dc8023211e2a2451e8355076a196c05685eb0d9e1e1c0a5819513c5021e00b803126ba2a8c53c805114a60f5c55f803b136619642e6865d050a270454b85e5053e006425b8a3d0fe2036c28e8cdf010e2ad40c48b230e9a1e2434e89a0810f2aec53c8a3d154617343f880d70cba0a7c5298703010e2a241aa8e7d1d4a2bd43e289770f55021e0598d6f02ae11444a486bc8063005c0288abf00760dd4018868110be2b843ba818901c228f40438985157609c424b8b012609021e57087750312294c55f8a970e7e17c42dc8cb90f5e021a070c153268a082450e4087809238f42854031802e29e40288a5307ae2afc01d89b3010e2ad474c86d326ae092c6828abb0f76038c01884f700322a2451e835517763c4c67484dd087e044416d4087802e014401d8087147a44f415e9344810f005c01d8375157e021c4c2808301c22aea043c01714f2014452983d70c461c0c55f803b152e1cfc2dc804924161f644c0850b211e123c25d80871512038455d877719be3a7c5628279102903863728912810f00c41b28abb016a147466f4051802e00ec028808726ba038407ccbaf0f79038655183ef0cb622fc3438685046a1acc1cd80d7213a17ac8ca801912e1021e3408baf10be2b845f2405180760fbc00b8a79157e26cc0288aa326ba173432e82850bca035c4b884b7073a0064a0d829f10860d8c51e89b51512036c75284391cfa225c0c489411775014600b803b157e021c51e80510c4606243bb8abb1026038a043d2f9007501461f7871d04ee26cc51e86230b56204c54b85b9130235b4544805115761b543bb8cdf102a021c170892080a30fbc38e8e95175e211461086890d1613c435985ef095100ee00b8a67157e014401d80e101f22aec9b4907912e204fc52940f9802e00ec02880f922da4e2207cc017157e038455180510076299c07c89b3033a072c55a40f9827e2a5a070c03b00a2005c55f8a6701c22aec36a87772226294c12e8a970c3e0f2c0c440e182b600ee028801714ce2afc51e862301c200ec55d95890eee41e40c484d914a500ee00b8a67147a03845518f7507be188c0288abf136600ec5449389024a323c1f48159027a0dec0c440e1802e299c51e862300a22afc4d985d901c22aec9b4877720f237c466f84ad0312294c1118b1b107e0334340885f0bfa377c58140e1802e014408580f92711014600b8abf14ce29e400e805115764da43bb907914a603840a6935d2b121c140c4414d825e2aec3bb8cc3044641e452984ad1be21b541a689b3108e17640a686110c3e17ec2fa8559152e035c3408a890e0a0e247ad8425156a021c5bc414d8bb204bc25690790eee0d344d981390d0217d4835862d152e16e425d80df033e322209cce9f0eee330c1118df10daa0d347ad8f250baa18cc57b40e1802e299c0288abb157e1ddc661822320f2007453c89b3147a188c0708aa318fa51241bf8a191c2a1c546a740e1802e28f4533805115762afc3bb8cc304464da42568df120f229e41a689b30bb20334340885f0bfa377c77891ff0ca600b42ce8dc8819b188c7ad85ab1e4a175440b839305da246c4c085b90981014600b8abf14ce29e41a6801d1366211c066812f02b62a8c9ae805114a600141148da720a60e1c96b92d501d208f2028c017019a056c9ae8aa301c22afc5338a79069a00744d9841f15123e0409c8a9700a22a247c083f5069a2afc4d9862b0e0a2ad40c4923916461e1c4dd82d902be035c45e815d029a0774087865b194e1b243a386ce82bf2e5c037887a829b) (q (ReplayFast.packedGroup 6 0xa445238c0d1f7a418c198804d0502269443a86fd02e6002c24a834d04b2053c4e186a11159042e0c484f7021618540adc8030072056c02dd03b02f62e2c02d815e82f720f441f818282b7005c4d78ac115661b4c9958d3b02b62ab442092390d4245c496e868d1f2a19cc144415b802e2b040a7883f069e0d340578a8714ee1d048b6815b1475042e30a8039002e06240d48b8b02f606b4844903b00b6210444d84d916924e3c76685dd0215016e41d86d900b506de3eb8118835b005c0d4817b17160624560889b0e0a13647d18a3b14ee5534420881b0ea64004111822b0e2a11e41be8293096505ee0c484f70356226c0d2405b8dae016c0bd41ab802e2e2c52894092656369c1c389351a124b5496b80e90dae3be443a87c305c60afa0d4c189113602ba0d2c08518d902be00b883f107a009c0c180af1571062600b8a6518da005c5328671001a299c30a84b3109e1e4404292dd1316200c44d8a5f1a76270c1af82c0830f0d1c1fa83ec83074cac420903b211227fa0bac29112d905ce033828912460e4c260935882df05e40b0caef08e9057e995815882b7005c30e83df26561b4c07389af10824c942f48353096e00d421c895b11d6249c8618bd3043607ec8898ceb05d61e4a0acd03b211253ec6668288829b005c54a8f21265604f600b8a51281226247c28b451f7e462c863856705d60afa099c753041e2902092c0ed14f9042e1a6915510820eac03785cf101503e600b8aa1010a27748898a47225a0a4453e40698a9624fa022c3470e663112018c0171582294c9ce8aba802f01a400b402fa07e1be200bc01700720114017810d002e042c7a680f9100600c453c8aa30d5e2aea018c0310d362e4c6be8eb7230e264c071410d9cde0064348410b9e9a2224569403194e62b0c536869b0cba17346c28ef925ba1f24437893b121100be0178c4d006102be50c837e806300bc01880f880fb1a7c3e48866806300bc05780311cde149c3484031815e00bc01c803102162a8c03e865d0b9a226c58b410b805e00e4444804500620014730802f1006042c2dd8a9c8217007450f8031108e038c52d8a4714da27741a68c0d13f6444a071c69b10ce1f243c08b930cba1734142873b212618f496e86e3017214cc4f440af805e00e44018045003a00c442380e30e82042c30a8ac31336296c52389e715360d348898c0d04960ee46d389ad0aca02bc0cd88da8217011400e802f0072038c3a080311006211c5b9810b14f2299c5298aa3156a0d3433489c11a3248e446d410b8062011400e8b73005e00e407187411006211c34d85bb000a296c53689e7181a1bec37e834d207e0922071c03101c601f655d8a6714a601f455140e380621a6c6c2810b154e2bb49b081ab00fa2ba2022c017008a0d841f180e282173614142935a81c7038c4448a49237a37bca74857b0d1d038e44493451dba2b1a022c017111200c40ff810d01c6113c4e28369008a45b407c8c4d1c1225e419c8487068a0b4410a8e4125864dbc32b8809196a1dd44128c0f024a042c53341259c0a042e0be8aa681c7005c0ff8031296e038c086801703fe200c018896d021626cc55d8a531512049436a807d04522a8c69186fb0f3e189c314877d152e28f42cc8ed11e46365a085c0e3021a0e94018896d108e0c2434d899314862a0c9d286d510ce444c3e587c90e861df45c98249138e20fc0dd864481c703e400b40b78c2239bc1a18ac902460fac1c89020810306b438a88a480d3313400b405f8da6017c46586f88063005c1cb8017189a00c2025ca970cb22a8a018c017006213a46f740318096005c01c88471cde00c47a68d4301021dd45ed818b016e2aec4d98a67154628f455a83df01ce26dc03492051be20e242ed8f05052502de00b8039009600c47a680810f42222405b80e281030d1c39b88890102200442e9123064a060a05bc0171e9a012c01c8aa70096005c2e68d43108237bc085806986a61e62018c04b002e00e4444803114ce2a5c5518971147a2ad48188dcb0da6174432d80b6806318bc025801700720434018806902660a4454e8a9b230e2d4a034c88907d201a4aaa88710c16181c61386050bc61a1c7fc41338096350c5b9813314b2295452f91a522aa2f8c13041338096350c00b888910b21dd43cc915503dd00c6086804b002e00e40188aa6821b3d3400b40318062042e4138a5e806317344138030816f1e6442e408f82ea2982025c017189a005c39983471112012c38284eb011e1f8c41b81730b820052047cc2d1ec62642025c0170e660bfc1a380b3003a023c551829114da012c53e408f802e0d1c39980b3011e0bfc44480b709d2267c428902f0f5e1f8c0ec8d8514ce2aec2e48a78816f1a441a387330166023c05b80f99112292205bc5cd016e03e40e28a5881f335cc7ba8a2a81c722fc42d40b78daa2c9a059c3e907960154621408f91121f5c3ca88de810f05e420e406987d2113c4e283691f120a3c20c8e0922ea0b42028c8411df228643a4403b8aea0b6406c822b0715005e00b88850076021c0c3403b805e005c01d83e3169635c46cd82f705ea1b749c6888505fe014443b8069011e183c6b085ef188e0e82028c1690d6a1174a19403b969635c436e875e805f014400b803b005e221422d88791ac235dc2d287fb06322d2c6ef853080a3) (ReplayFast.packedGroup 6 0x4d541be887f0d46198425986cb0c46278a061c79102ce1e3c193890306620bb448f88ef05b21dec114800b050226b49aa824310920df440b86a31059029600b80270e06502453b834d26aa0014124869b0efa15942b38b5d105902061d280510e06009c04081670ef61e443c780ed064e245c4b4869b17260a0c5d6400b84523ef4198828104b2002c00086d91da211f2040c017074a02040028a870d362e4c3c0873b22da2812040c0172812009c3ba8567000a2a1c124869b1b0a2e4c41f83530f021ebc0528ab90dca0202052c69b00fa1d0c40e4051802e1c0c01d85d914ca262c53380a514aa031c13b80c31a7e1e14426819f1f9a0e0c33a8be3024a0144173891d1bd1030e06380a514ce030c531873304ee0d1c00b8a6314aa262c532870301f2212c426865b033e19d45f1812505ae0b9c81e8f970df6295c530883d0fae309488b811900f6227c0bc899908764472061ca630216005c0618a64824b0b6445988eb06aa1104500911706ae0952085c017018e0d1c39980a514aa299c4c58a650eea02143c788ed0b5215c434d884f1afa1b2c0cb8860818f029452a803b0bb2031c00b8a651a7e28fc3c2884d033e262c5338fcd0cea44dc5f1800506e622cc48f82e70f1a37a2063c017018e298c51f80a514aa299c4c58a650e0603e4425884d0cb6067c0028a570cea2f8c45982e70f3e3ef4530889f0fae10ec08c8aef02f244744cc40f9802e298c52a8a650e061dd4042877b0fae046452b8dbb01d3110481589ea818f005c5328dfb002e029452a8a67131629943c780af109e0014430869b17c637740cb87810c3e1f92057c0170ae1029653380af014a005c532898b0292295c8378547226e141443540a5802e29944c58a67015e383c69f8785109a067c32d880311160014a5b867506d2113c4e28419116623440bf817909ca0b5c530829900f614c437281191a3a02942bc84ae815f298c05780b3a70e02ca057c01714c6262c5328a3f000a52dc8eb8369089e02bc425884d1bf619dc459841b0f3e05e40b08a60815f005c5328775010a1b943eb80818a5e2712028c37d01ea21fc696403b802e020401d80511542104c28486610829016e2e686de80a3020401d812500a2016c00e80af0a12173433390c116e640ec36140af802e0f7c4b691cb027e0532028c0170102049401d89af157a2acc0ce8a9500a200744b683df027e28ea028c017157a26bc028850901f100ee00b87030076296c550810b002e00ec5508a5b01022a7c4cd8d3f0cea198433b850901da2a8c81d8e67226e0b645908291198229b40998be306f900ee00b8081024a00ec057801d12da05240768e66815f00ec040805b824a185402d403b802e0204092803b003a25b41ef83cb147500ee00b8081157a26bc09280510a1200ea028d32b0c2a173432e82850cd218e44e0829f160a179436188c3096e1f9c86383db0846235c49989f48077005c04081252656185455e89af03ca44dc0578a77069a2f8c7e6837d0e2a3be450c805110823c8401d80e8815f005c040812503ca185406384f709b206ac9d98cc1015d049600b8a6519ae298a085c3dd07aa03b493440f9802e2dcc5898abd15822acc8f988690d62219c36994c31a76070c2c684bf14fe3e044e340c7818e016c07692af22da537a063c01701024cac0638a951e42072c30c813c81d3005c27b89af157a2b0453b8a3b069a1c144208a5128120c2486390531b4e4b5c07485ca81cf326c4e240ada70e061c1454081802e020452d8aa101da29f40ba808114b6042c5458691100603e43a080391546005c5508a5b2076393c4cd91d705b2258c47e82ed01da29f41488a47181a418c7de918b0092144c01a828325ba0e1c4248d188103039c00e83cf02161a44056896d010204940a6c3df0d2242240768b730ce205ec88a89db14f645b45174125808a049402a4081802e039c0858691003a02b41ef896d079e28ec092801715661b4c54a83df147626bcaa3916d04460ddc54380811081049613285c508b2404a056c017001a29944c58a6714b219c425e8ce517e64b7441d8a61015a53ec2f5884f0f2212cc0cd88b3138600145d08a5e81cf00e400b810b0d220494073815b097a009c02d8ac115661b4c69d89c9107e276c556867325b9039e0858691024a016c00b810b0d2204944d78ac1152a3c8432c814d26561ccc0598a7717c611e454380e7025e05646728b050966173c57c4159802e26bc32d867306fe2ae432a80f681cf005c53b834d135e28ecaa680e7103608ac14985ea81670d1c39980b2824b005c0068a651316299c52c867118da12f467292dd010a1e443c7884f107620fc2e885cf168a17ac259819b13860b6428e8a5f06fa28fc88b8ba114a9042e00b810b02b2296c550896d052204920acc10b003a06244b6815f007205620afc33d1cdd0566085801d031225b41ef817302b20cf451e415982160f3c00e818912da057c1ef867102f604fc51a89830da64b7484481591082088c3a5903b1a76053c295417b8ce20de44ae4173802e0cf451d415f87623742085c10b14b6057c0b98039154505ce00b8e6f1542266c0b98a9b01da40ec7278311029e270c9aa916d14d905ce2938e6e82bf042c27b880300722a8c00b8aa114b6393c8eb899b20760b6447e82ed16ca229c14480ed14fa))))) (q (q (q (ReplayFast.packedGroup 6 0x7f400d8803007617649b68b49215a393c33a82ed00ce247c49c91371c9e07f40238a0f04523ef46f4954f0b72187c350950480cb005c01d801b005e200c028810b027e0e3454a92c7002e09dc89b89af039629dc1a68fcd2056023419b88ef120623640d78a8702322054199806100ca037a08cc7750f120464199943c827f005c01791370036042c3728803007601440028a5128124ecc09f8a950e7e4b1c30f814d0c52182426a8f4b002e41144d7916d14ee0d3481589ad172e0df40cd82d9049232ea0a6c017152a294420188bb0f3504fe00b802f2766006c085803b092e04f6313872c8217005c4018ab926461d8cabe8ce11cca0c1c2c485570386288a00dc02f1c1e005c017880300a200ec4d78d8521321a6c3d7934f0f822ae4085827700362a5469b8bf50cc6197c8b8835f1376072c06f8a768217005c372869b10061c0c52893b329fe042c54a8d37258e2fd4331917104f5042e3ab8b5f00a6075c4808b0c81f32a0c0a48a7281e3110413f886a810f005c4488ab8805f005c028803b005e021c5608abf136603e454b80ed2076393c54480f10e660a742038abb1d5229e436a83011f2e12c41a688410512086411182a7072608fc06083be81e3005c560903b13662afc529803104523eec193890320c603c4a6240f9810e2afc017803b09ee030c00b808713662afc560802f00a200ec2ec8a53271208a481d8e4f1f760bb448f810b1bd102b60768a84810f03e40178051015a021c09e89ab0e0603b481d91d71c9e212c54282d90cb6052453a8be30ea6028c44f8ab7087603dc3f682cb226104f64d58775010a1e443c781cb14ea0d3470680ed05122a145f1875302320d7c3d79134810f00ec3998347018602e401d80c301661ccc2ec903b23ae393c043834d17c61d4c5c5828906be1a7c43387af23ce10cc05a88751082230424986f8810f212c32d8e4f23ae40ec076898f084229ac144808711e224bc539940f0daa3e5c03e84b11da61d3c11185bd0f960ada056c01700a200bc07c827700762af40598a77015a030c54a80170ea62f8c381813d150e04fc0db80870d062bba09fc0171f462ae437d86f91be201f411184b109760df44798931056e16f209ec44114022ed41ab8b1481871ccc587875709d62d7c05d882910e102b600b8775005e03e40288abd016629dc05680170ea62f8c3ba834d157a1ccc4d782770e06030c54381b715721df403e8249011a086411188ef054e0954131825f077e0ebc438810f0876183c2788e732519030e3a98adb08822ed444f81cf06be37c43be8c8f051102b600b803b015a281406140f1836e2bbc34181eb01e104962a5877282171dd40db808481f3005c01780510e0600ec2ec810b157a26ac9fa8a4f04524e7481d91d71c9e3ef455b8289064e0bb44b08903123e0a0c831835f0d3e219c3d781190eea3e146f4850101f1042e002802f00a2042c01d80c7024a212c32d884d085e10b42ec802723ae0c9c176806711ee247c49c8133027a1c0437d84ad107a285209ec229044641a409e8087836e03dc57784510596021a09ed159149a1bd4258807d0b7a14d415b87cb166104ceac28de8824b1dd404287910f1e1b943eb889b036e10d49d29419132621141a580fb16820e1c0998a6905b221249aa84b306f9042e00b8005007600bc0288a5128122a1c08584ef1f0a20f47d184ad1b4e06dc06b8aef0d0617f2085c017150e26bc3ba81b715721df4124834d14ee45b450280c3152a462c07fc017135e0d3401a8a7711fe45b451d80491da20b9483140c38e62189c3b2875716be4b4c06182a881f301242894081935a066c5cb40338c4e0202017c017006600bc5608abf053a021400b8dfb1581020600b889b0eca1d5c5af80bb25a617e42fd87e30d6e15dc2e0863121ae20ca017c02f00a240ec0b380ed006600ec04089ab150a05246fd86610d36475c53a80850f020b649aa838d06fa2a4c30f84b2818f226c587862716be2d2496980c38cb617e2040c3470e6602046fd80b98eea021447687d7184a3cbc5c6408191360552017c017157a00cc0598a7700a21d4c9aa834d01721ccc4d7869b172636146be843b282a1ebc8f38433016a00bc54a861f1e9e030c04086630d92065c10040c3802e2af439987af08661c0c6f88ab9042e19542bf80fe81031de4196828906fa236443a858b02da1bec11184e0805f005c34d8abd0e6600ec27b80ad01021d9450284cd0da200ba05cc03300a2005c55e8775016629dc34d834d068e1ccc4d78d850f5e20cc9aa8d7d0b52020454a861f1e9e1b1412486630456153446d4081802e00ec0568a050d8a196c5878b5f0c4e2c1a019c01700a200ec0198ac11bf6005c5608a53273a2aec3728abf0fae1dd43b5852d1f7640ec4d98167064e240c11485d920c6020444d8a9681033eec81d8167065a236417680ed0452462c02480350002369c1c38817109206f2019c0811bf6005c0408051157a2944a0484ef0e0220ec41e8fa30daa12b46d390c90186005c06b8a51017200ca061c0170976226c54a40b9802e1c0c01d8423150e1a6c6608a7726aa32744164033802e066c4d78327121a00cc21b40a580c615942b3855b0dfa46a441d86d90dae06f432188d701720f6a040c0510e0600ec2ec8081004e02943c8878f02ce04cc16c80c31482) (ReplayFast.packedGroup 6 0x3b42f08e711a76393c64686a122e22f8c435843b05da2d5c5b2880310820d2c01a848d017a028c13b81fb17a6135426b90c3062e481436680850c22036487c8dba81470d2c435843b16e6200c05180c501b305bc20d40cd8cfe1e5c43940c5810a444c57640bd8cc2250a051c2ed006a0d2c6dd90692042462c51686231159006e1f481270e1a006c00a4059845208745b489a509260e4a012c01300161b4c2d9800f16e6200c01d85d914ce17847388d3b00b220fc0128fc10cee295c62f8b49109e06440cb807f02de27146908a5520560df419b80a311c624747fd8277045a1bf424984c10bae187c05a84690a961a5c2f140a394aa20fc51f8b2d04960ecc24c80c10bad01fe33b869b0ba619046ee86cb0a6e187c2c8405994ce002c0078b730da6004c420834b004a3f0433b8a5716924164026c16f0836358c0ab8871004f15242f1402594ce1b4c2d98c8d0d422cac4338a5726c2005c2f08c8d11662f8c4278a550cb615c407b816f12dd002e009800f156a00ec2ec800f14be00944d191d72076393c176891f118e0a2446982d912c623f4475832d01da2a04401800b1496009c026875314e20fa4227916d0e1a28d476f848d0c46043c2eb80bd026e0774921404da076268c8eb8e4f065a03b416c89630512234c0138ffb125e23c441d82b7009a0a0c3bd8e191f2e16f423888b0809b40ec4d191d71c9e0cb407682d912c60a2446980271ff623ac47e82ed118e247c00582551222233441f883b0146227c67c844b0766030408b85d70c4612542598bc10df204c44ca40278d3636148f585d50cc21e043e8858b24560c32005c83f107608a49ce800b20c6444c6d389ad1f7a0a0c02c88491a5e188c25940258076003c52f85d91346200c07691d71c9e40ec54082d905120bb44b180251496009c02688410da2350c36a887502de0a0c037869f19f21d4c4e28a7080df219ca7f87af016a152c3b985e3059621c2026c9a3069a00d4538848d07d2113c38640278d3647ac3308283105900968eb903b1c9e0bb448f82d912c623f447588a5051208a49ce800b20c63ef45cb8283069a210443a80d90a26187c0264013802e200c007803b0bb229945598ac10da639c469d8013011620fc91c80c507f200940138a7720560cdc1a4808d1ff624e447b82b700de1d040b7807f240a124c2eb80c1194e10ec690841d016a0b2c2a588710bc501fe00b86d31ce234ec41f902b0692257c19b8ffb1216232491c89af0f26018c98d8561086e0e2405e8d2f00fe188c24c91fb0d8a2f540988865194d01be00b8ac115724e6c4298499192d009e00b806f1565009600b883f247209dc69d86d31ce238cc34d8b93004e45c45f181bf14ee0fa48b68bc31476281411f813b19e23e543668bd309fa0092062c0171566022c41f92391a761b4c7388a8716560cdc04688d911ee031453b941514023cd45a98b93049e04b2062c01715661b4c7388d3b1656023447b8337011620fc91c8277100617641d280a50e82009c7fd8c050572135424c8d270bae28ec50280bd018a030409b841103ba10ec92140278ba6009a052c017156639c41b98b65069224e455c939b1c6609cc64f408b802e2acc3698f0510822a1c1a68a7700df0fa4227870d1f122f0c5d2823f025647cc00a87af2736006e38c84ad186e2b32009c0171582003c5598d3b0da639c453289af100600ec2ec8a51281213bc002935f16d21594124834d14ee006c009816f1389004e00b89af0aca09241a9883f0d362e4c40e849100262ea2032cb87163900be017804788560e62017d03d0da639c42f089c30a3e01ca013c0170da626bc1a4837312be00d44209239102e088c11c8b428037005c55c8ab31a321df45b489af10a6123c07f8ba88027005c54389af01fe0294124400f803614240178e0f002e00bc013801b001a142401d85d9001e09dc02386e500262dfc0678a9514ee187c1a6805109aa13cc7a5917b01be38dc3318d1480a31b946378d5d047e05a46924013802e1fa43728741100614242ec87750f0e1e240c2876d0a5a0abc5bf80cf152a29dc963861f069a014441d85d3056601940ef8013150d0196111806f0002080c09a823f2306142a028c34d0c3e430442086d70de642543788b970492140c0cd8525112a163416c88970821011e00b8277100614249b68fa315724c8c37d80471be2088c41f80cd14761c141e58a9514ee187c09c400f802e00bc401801b001a00ec528940920f22ae437287e900a213bc7c2883d095a369c06b800f14ee019439f9129029901965af8ae5139d014600b800d14a241e455c87e90dca200c3ba876d001e0ba439389cf0e7d011e00b8046805f00bc00d800d0a1203b401c8a850cc237ec5a487750027004c0b48140808f2104782834d129d00be00d801700722af200dc02f0036005c40181e4803700ec028802f0036019402380f504ee1e1469f80ed215a07f4426842f071a475c1c1832705b229ec4818149066629ac40a86bb011503d600b880326da09dc69f86750cee03b485681fd226e0c9c03382d9120624e41998a0f102a1aec04580f8808f011c028802f00ca07f4184801b007617643c291d7215a213421782ed05b2247c08c81330c3e0e0c65c8cd901ea1a843094119a3ae00ec2ec84f7092e37a409e9068808f005c028802f00ca)) (q (ReplayFast.packedGroup 6 0x3ec44086971a6e43cca1d411fa2da02bc0c3803b000a0e94a3494bf0f722ddc433843b0a2e1a840d082fb138d00ee01d8093803a000201dc09308b6207c96c803a812702bc0c38093023e297c0578a63131645b44e98a56823f02bc04980ed22da06ba049c0af030e05d4049805c815f02bc000801d016625b40068001015e0074059896d0ff200148c640af815e00042ca801c81cf138c273910d103d02be01d811f03ba039c4c58a6700ca02bc8ec88e881cf000401d811f0ff2007407381b683bb00ec000801d074a07744c58a6700ca495452f85b3029e077c52b818d001629820efcfc1165632320eec03b023e00041ef8063146a1b4c64381b70016021208fc001003a048c7af916d1a4e168488681dd023e00541a38d3c83bb0074634858112da295a0ecc4631c0105fe131953a805b324c4388c0f02ae00540bf85e30ca620242b6802c81cf113c8b680e682e31a6c33081711725075e341867f00f506365a98d7f031a327a0e2c44f1a6506fe227836922da271420c8e0909ca121a061c86f15a20d7a019c033018506f61b48edf0afa54fa00bc01712cd06ee00b8630836f005c41a41b1802e16c20d7c0172abd06b600b8a048357005c163406d802e01b20d4c0170abd067600b859e832b005c17c418f802e554a0c4c0171425061e00b81e4830b005c1054183802e4dda0bdc0170ec505e600b934e82eb005c5894173802e2ce20b7c0171ec105b600b91ca82cf005c94e4161802e34320adc017258d056600b880c829b005c790413f802e45ca09ec0171f4904ee00b8eb28273005c7d14137802e105209ac0170d6104ce00b8e668263005ca80412d802e4cb2093c0172a8d046600b92ce822f005c86c4115802e104a07fc0171d9903e600b8b4681eb005c75540df802e38e206cc0172735033600b93228197005ca3140c5802e4db205ec017282902d600b935e8147005c4f6408b802e26ba044c0171571020600b888a80df005c53b4065802e2992031c0171475017e00b8aa080bb005c55e4037802e2aca01ac017158100c600b8a94805b005c34a4027802e1eb2012c0170f45006e00b8a508027005c543400b801605bc0ab86a9004d00463c88b80801703340b7841d08360b141b7807b0a961a0c0164001802e003c005850900022acc3308d3f00722ac2000c0110036003c005800d0076005c2ec850900621d0455e94c316e61b4c012806300262a1c1a78c8f108233a400081de8063005c55e94c316e61b4c9b68b3926462ae450686fb19720bf2009c0170a12198c03194c30da61d040098a77069a2c8c040884119d2088c2ea8817087224cc31f8031071206440cb84e11ee61b2a018c66300c606540c786cb17621382012c017157a530c5b986d30a12176401a8741004a0d3c42085d5006e16dc3c38a0d006100de1a78ce90da62104a6182ed05b2077c48f8223049a000437e84c10cfa0acc0f0837c806b005c55e8b730da64db459c8a0d2226017c3854025802e2a1ca6186d30a121d040098a77069a2c8c42085d5004a16dc3c38031a2261de49fc8814804b0d3436982ed064e205c47b822313a9006e007801116e6002c28481550e82003428481670da616cc076866123ae383ca1c82ed064e23dc009806514ea20fc40b8223049e38741d78203061e0aea009c36905be1ebc1fe87ee802300e4005c017001e002c0f290d900222acc55891d701da40ec7278d3f1c1e44dcaaf865b11a22abc07b809f05f60b2c67c8c4126aa29c2008c017001607940078d3b0da639c486c801127da2af443388690d621a841af834911f624b400983f9138e0d346828841120a53da009c017001e002c0f286d31ce234ec01d85d921b200449f688670d420cdc6c2870b10d24d7caaf82770116110401b4011802e079469d86d31ce22dcc2f080ed2076393c85e955f191a4d5496786a122560da44358b7322da540c19f8fe9115a401432d866100922cec07b400b801e00ec009800b004a01748eb8e4f01da2a2436985b316e600c4008803514a6016453c844f06d2006c61f8abb047e1f1c8f940599bf209444fb40358da608a42ef4011802e1b4c42085b31c9e475c0338939064e25a448b88f705da247c14480ed0bb200447598abb1d521bec6fd84930982088c065851a80231b4c42088c71512200c2ec874105760164529801b14f2004421d8157075e329c2bf824f01821f4c6a983da8023004422683af194e093c060881707b605bc246811480231d045ab86d3100606c40448ffd0fa634743848e1d0932137440b8393002202d4577854b0d06266200dc44f1dbe04ac7fe801a80630d3453c844f06962dcc36982ed064e0b6401a8969091a207c52980310452177c246806f06fa136c5e9823f079a3474094406f8e82200c04487d31a3a27dc094916080bb03b436985b3001e2dcc01d85d90bc239c469d8e4f191a0bb41938067065a0a24350917117c6231c5b28b5711ee24e4433886b1afe0aec3d7843b0376028c02c805d017a3fec0378253010a2f4c902849909ba13e430f86cc817b174c33085370c8101be435843b0bb23fec0b7825317a6106c24c884300de230202eca8314d201745214059907e369c02c8d2e80bb0fa4386828f091a14dc02e86610c81017637583470a963a3c02e84830ee63b0474895188147003c5b986d30b66) (q (ReplayFast.packedGroup 6 0x6ea053c01d0a12029c6fd40a38402004c02c85090146017c2e686150cba179428485cd029a071c0d540a3800204041f881f30402016410492fb0c524bbc01e84ad111e15dc06691b90fde028a104d13d0001081e4d5849b153d08060978059040a0804000805903e608141f8816e840b00040e380188407490400042018d222dcc0f980590a12198424d813683ff383c549416f8002040431492fb25de00f432d8577169246e43f7816e83fb067401841c7838e00020fdcb51093507ce01c805883e300740f2c5b31165077e0ba8d84839f00042a584c28383263c0c841b990d22b6c28f81c114e506de3b3887c8343263c3358a74832300740d040eb80025064311913d1459024e000867f0a8611ac328839e80e710ec886886b0d2e064a02cc05901d6073a033c01d228e31d48a14059800203ac039810d01d601cc0498ab51546061c4d98a8914f21b4c5f988031f82475c1aa85b300ce0a2402c884112d6128c346409381d601cc0498a8114e22a6c81e86711f822f8c8eb84b306aa07ea049c0730da62dac2d981df012503ae03980eb002600dc01a805f19de053c595837316ae0df441386150da6022c0db87af01b205d4093801b033619bc3ba8aef0e2a27440c58ef905b1049e00083e3006e2a94369805f06c215f41a38871024e06e430387750c5e1bec9028c550e6e08648618afd0549049e13b80370da60e9426a80e70e1e301401881f1024d03ae00e819116e601cc0f28ab515462a249ae8a53027e40e436994fb1f820cb449288c91d4a21042f385e506ba2b3c07541e583222dcc0398093207a019407c8a9b100631b430a86711f8212cc8eb8bf30b761dd4042851f1822066e00083e306c210d457d86ed0ed61db42a4820d221a0f120c8c00106c215f40398b7303222ad4551818715124d7409f8803068e3f045f986d310962d242d987750022258c0cd81b90b9a0a1424d8ea5159e17920dcc001154a21c4303860f0c5e04ac39b8ffd1d4e00520cdc6d309aa039c384821b152e161c3e9419196e601cc0498191022a03e46368fc11656053c677801106f90646000880300e6024c5b983610afa0f9481e8065153631b430a867123ae3f045f98775010a16ec259851f10e221a43d784350e1a44340c9854901ea4832055c5490b4d024e00e81af150229f40658311100634ec636814f109e010496e835e80ff017407d810a80e7007403981cf01262dcc05581f3035e2a045348a891486200c85085e118a640e45f18b6f0cc21a6c4e18197032201fa055cb73033602ac55a8a7914a63a64369835523ae3f0481c8d0516160b642c7889681572dcc81e806514e206e48eb8fc116560d5488b869f0155066e0008b73035e2a045348a89148646644018077049640e48eb8be3029e47cc4e1835f0f5e062c33b893b15de213c21a8197033642749a28a2d0c46189420741cf811600dc009803500de02f4369835500ee2e4c4348bb516a62cac5008f35011a0cdc0e7882f11ee236424a80ef210e1bf2049c07303ca024c0f9cb7316de10a421581f3156a29e40c386d306aa200c8eb91eb00b221041768327102e25a425141f3805e1a6c0dc41dd8cfe4292049c00107de09dc03981dd000f2dcc0428d431692007442684290856176404986f90df64c6c1a584950e460a24420800711810776000801d16e60fbc13b85d903e62ad453c81870da60d548eb8fc10b66210419682ed1ff623941168b430eea07720f9cb7300021d0481e81f3085613ec422834b00ca06e453891d716561a7c0fdd11719f107ce81e884f109a159c3c28fc103be0c9c0dc8a7112d21a7c1aa91170fa22b6a0f7c00102024bec341867f0d65079600e81af1502264c5348a8910061b4c8eb85b31ce22f8c4e1818b0cee213c5a48c5f032e064457781dd0d3601fe03f894a83bb00041f784fb068e211474a909d0fba152ca168153054501ce0398013006a00dc0db80ed01b106de000836123e621a411f843b078903ee33f829a80e701cc07d41a18cc223a207dc0ad01f5047e000827d246502b60008b7306c20f8c05680ed80020d8407640fb80020d845408a8914861cf454180ed93623a3c04a93c280e700040398b7307ca0d841d280b501da514c1ce80ad000208c41ca40ed951250640b840b5811e02be0008b7307ca0d840d1857d0cfe21c412d80ad9a86024e00091ef155e2aec2d981de811f00041f28361034615f48f7867f10e2096c54140738002046c31383e506c2068c76e80e7007613245a7860702561adc2cb8ecb0366148c29080810542122a032d03d03bd00ee000862706c215f407388710c0d00761ba8000802f116c6e6400f888a01ca006cdf921b50006049800100ca02b400680cf000200341e580b480030034000801d001d000600680cf000100165f5899a8003005c0028001003a25b48c687f8802f02bc0c3800d000200740a483cb0396446c04780c501da005c856937b14c619d489b87671cc9003601d800d00ca02b603183df0001003601d800d051a0002006c03b01f602b4000800d007606dc08bc3e91f1201b422d81bd02d249fa056c0af015a045a07dc7f9000102b60578187007600041ef9502807700ec056806512da000205ad16d016902b601d80ad1dce0002056d16d0076047c057800d015a1424330845b07d606849708f470646) (ReplayFast.packedGroup 6 0x16201fc0030026016405f803f0062067402f80310c32053401a8b2b01d200041f180310372043c091812b00c6015431780450036059c6ca80d709aa1a4c4a286a90c0d00fe00180bf00be200c01a801300b200fc2e686150d3619740508b930daa1014420403f806a2cac01f80e988f201ba01fc0010e620f8c01f81b925a61a4a05fc003006a004c02c81ff006206245c980e90002007401a8bb510d2200c0458703165607b404481391d4221bc3e586fb095a12ec25888e1011a0d241be92ef11de24e403185bd05620ad4457822d0872272c05f82588313000421d80bd031237341f18b8f021e080c1ce80d702cd03a60018803006a004c02c87031656076c03780bd06aa2b6c0748f35176a445c3a287ff01dd076e00081db00b10806144851f10f906e62c08871037107fe001801300b200d40ff806f266e35f20ffc00103b70f8c0dbc71d036d06860d0809796a2080201fc00107c60d846079221078d009600e884f18ea17aa001c00304161422001c03f0006025c01281d12b1106e600083e306c20f245c7860f08b23b1a0dbc8930001025e0018085007e00940f990ad26f6061c04b81db03fe3ac48378546812f00fc0c38003010a0094425865b03e642b49bd805904ee03040dc800107de1c741b092c1012e4edc9e181a3046214e2060c085156e0e0c548403f80b2000c06081f3007e02144268429085642b409f80ff0daa4c6c03e8b2b036e0a22060c0c10417000c0aa411d80021ccc1f792ef25f618a40808577023a00f48dc958b0d6d07fe00180850416212a0edc001248207fa060c0011006000c04280251692213432d819f25f6076c0f981ff04162a5c4e68abb147a29e47548f970daa0d542568563096221042fe851d01ae03048d7420b8006021485680590e06082c0dcc429033e1b5498d8b2b00fa0a2443781b8841703a453941ff80020f8c9db93c30432035c7cb800106c22a4451b8857149907ce04290ad169221340cf8a830daa4c6c0f841db8002009402a800300b20fbc3998347008a4c2c156823f0432076c7cb8aba83b7000c0ed8a011f2e29ca0edcf97150506864cd81f28137000437283e3105648845c783c7013604a2001c00100b2000c10580250655026e3f591e68007009410581db000607fc3308659026d000e000805903960fbc012820b0dca000c422816f06ca30841a584f100a216b42544003841601640e581db0e820164381818725d60684007820f1e6a026c001866a8417076c11d80590fae00941058214842f087c5bd421580021b941b28af10eda30841748712841f03a453a41db8002085401280590dca083c3ba884b0cb6085c000809901da4bec0ed420f8002016410a80250dca083c39f8698841f000402c8215004a1b940e7820f04cd086e00086e504cd083e28486030ad6134a0e7c00107de00a428486e503de083c422842709e2180c0e785ed0951085ea91806904cd08560f6805884171f5c22940e986aa03a2103c0010fae1b943998c9308663c248f3928d213a44843fe831a83db00043eb86e5014e3a54610871323ce152c39982e91665051e3828146836b00041f2837a81e31e1406f40a795e20002012c059004a033c28484eb014e055428486e50fd231bc6fd82e90f49029e28487351f4e0552012c025047603c2012c0f1014e00940008207036a006410b8058836b029c078818f00b21b943ba8dd11096196c0da80010dca37441f18187010201cc0f381ed171d06d600083e306c206d41cd4207800203c4053805901320094578801903b507ce55181f314f903c605380f1040e061c0e8cb4926f604cc06f948b03a21272103c0f100b2021408980010c4e020c0698d670bf1044e0008361257a2112078c113042a03c47378e4b040d03c610a820b014e061c975862701e2068210ac11300b2085410582178dca016473780a71c96061c09984eb18124e3c5368a7525ba12cc1f9421580020164372849704cd083e37280790cfe0b22105c059022603b47378e4b0052081e05382018322061a014c00107c60d841d3802880a72d7c095829900a5044e0008113003107ce3358a9e83c31aa47e141139f420162053c0390002029c02c81c70032226c02c8b49010a04fc065938f1e6a06ac0898478838f0004398836107c620ac051889b09b202146fd80c91c5a1aa437f41ab98da28c2053c0c700b1028e000836107ce1aaa02dcb83040d01660f980590146016c0098063035a017428480a700be173432e82850bca0a7c06d80010a12017c2e68037011606ac0ce8ea5096e282421c823f124e13745e940a7806e017404585090da6029c03781ab06aa17542e981c70062056c33e853b056626040f089290f12239c3f341c780de0174045850909ee189c03a85f50cb60a7c57a826e80eb12b403a80cc814f000401b836108b628245ec823f23e62f4c0b98e2f09aa3a3c30090f880b7028c0f980590a124bac02d80a7038e3a340ff80590a12383c0f980590a1219845a487411bf62dbc1758b7310c62ac453a86d315ae0d542ea8af504c237e423087de80b74bac5b98e6f01f237ec04287410cc23f045b7813705d617348a185e50aca0a24176892f0ede016c1ad897b0802124492c41c780b2029c2848661169201d600085090c4e020c3aa88451d2a13ec656839507de17ec11b84c900ea)))) (q (q (ReplayFast.packedGroup 6 0x11e0038037000600bc03183e100361b4c1ec806f006a004c69d814f16560d24052892d008e017c4138126808f00040038003005e018c1ec806f07c2006c1b080e700c100be0038035002600dc001802f00de02f41eb801b025e00d4045814f172621ac35081ef01a2017a017c007000200dc01a836d08762e4c552401f94a60f8451e400f94da0f64518400d859e06441f08986800f000c007802f000e3b6c09784b5059e0004003802f00063b6c00c800f16e60f3c023812f001a3f0405a80510d2e1a7c02c80a70f5e00040258053003e13d4303860f02420514a1783a30eea086463685f280a702ac029809e808f000402b862923564bbc74181510cb619fc44791b900f62d247fe89d8800f0004017800f001a000c056812f0032001c5b98047093602dc14a80b4816f000400183cf011a18a48d5810125de210c32d803d111e2d244258ffd13b21dd435f40ad936a3f0459580b707b229c44c780ac816f2cac7e08a35130602b60a78212800f0004007802f003204bc003800d1f8202d4028869f00b20004006800f005e001c09780191f8202b405ac01d16e62ad409f8a7912e22a8c36985b322aa17aca7d8302815b00040178019001e2dcc0978007001a014434b869f015a02d43d7850510d102d6000801f009613d4303860f028a499a056c0010156178c30280f5034e2bbc90888430dd603cc9ca40ab8a96309c0b2409f8bc618140d38ea280a71bac5b0816480a31ca46be813c8097027c35485490bc6064c07a81a715de498a003c00104ee00bc0068003079e07bc4da804b00aa001c5b980511d2a014c3d78867014f21a434f850480a7000484e854b10860d1c76081250ed62764658831d0906208c155405180023b740d18aef0125012e3138050805f003c0068003009600bc02940a19336021e0c88aa2805f00045b9802f025e047c1b6849b08762e4c551402f96e600bc0c883e114a5014e025800d00060f3c029808681371aa46ff408780020d8405680870afe1aa402c87db0a92066c0c985e3034e2bba043c6ff221a01d47b880c880a70004025800d023e0c842fb8123206e1cbc0f08871042208342bf860f184e168c3b980588097003c006805316e6021c0c8804b00020d840d180790afa01d43308b4904761f6c047c53d24c502360008629034646ac2bb92ee810f0004001800d00a60d842be8075068e0f3c43880b5010618bc303860b09da1c3409483c304620a8a041c00106c215f443880750afe17dc09183350c1e13b42d180f301aa05dc359807918b60164039c43104b5014e00083610afa01d41a3873700a619845a4823b00e501d6000953f0dfd01ce2e087db1065018600086270346170c26481b280a7000407383610afa00ec438860f025600542bf85c100a601660428fc11692213409f8671291619d42148b2b13360802029c7db0155003e0008003001e014c76d80191da9014e000810d0c22000c1e780511d1a07bc8d5810125de00f42bb84270376127c917860717f64dc435b405180020f3c39b803f0346170c26483bd0a2217ea01fc0830001003e0068045007e000c31183cf008a014427b8053146a28f44c18a270d3619843698d3b2142003c5c9834906e610144968841048a205a017c983146a00bc51e40538002011408f836d024640dc94b91df26b901460008361016e44f40ee8edd276e01ec179888d0d52474a022c0011d1a4904348403f80020d84308873701ce057c0d185c309921482006c01d1006000c54089931512003401f94b914d20f6499c8a2d0da6053c03b82cf0b0a07bc5f18a7d019611dc1af8040807f00041b083a5001a000c1e7817103e6211474a86eb15f604a4386857d011e1bfc03987db0a9203d40c1879724c5003607583108007000400180530062011402e801300b200fc067806f06aa14240458061001a006c39f920b00a220ec2e685d50ba614ec02f8b090112031409680cd0f3e087c28e84ad087222549778063009216bc70a87b5112e102a028d1451081003602c8003007e011402980310026033c037835504ee017428480751082056c159800d0296014404480c5025a3a7c40a835f05c2364a028c00100a24bf4584407580021b4409c884525fa0142030c61f0061014e00180450026016401f80cf00de0d5402980010a12000c02c801900c601842e6805f00ea2632030c4eb002601bc1aa85090116210475286d102721b5c3f489cf123208fc174852d1e262eec3b6810f022210f40c7856f169e15d403d805f0c7e0b5c0b540538a121cd42a28fa700be39ac0444045807200fe001803f00ba014c01a801301160164837804500de02f41aa82571afa2b6c5008f3520562ed43d78337011a0dcc46c88ef11ee018416a863b102e07e4208406186aa03bc0fc82b905ba0184a7c4045800600d401f805d00a60114043805900020d8404d81cb0e7d014e001803f00ba00d4009805900a601bc12b8adb140202840444053814e000c01f805d006a004c02c805300be173406d81b50036017c8379099001e02fc1be40db80ba022409c817b13c2399205fc5cd01163e8414281ad00c61a6c32e855501b626842ba82270fcd014e02c80a7000600fc02e803512e6014c04440a7800600fc02e803500260164085804500de2b6c50080a18f5e2b52022c003007e017401a810b014e) (ReplayFast.packedGroup 6 0xd8c00c844f2346028c0078d411a3a2bbc2e3839d1352050a007c01d16e6000c1fc80851692350c426931b033e0792002c00100064ffc1f8812f02360a4434880050022003c045803500de00c40a6819d17c6001c044807d1d4232640c2877f0186086414483a30ce627f2008c001068e2e5422a88872889003e00182910d2206940fd800d8006001e0008363009900168b68003800600340078005008e142433080391a7e001a007c001001a0014001800f12fa0052007c005001e04bc00882050045003e00080050406006400183cf007205ba006c003004e0034002850900c2005c00786671a7e00e44ce40278002046c00b80050a1207f4000811b002204bc00b8023800a14243308d3f00b5005e00680030022005c4ce8003001a01841348004802f0004080800500060f3c31492fb25de02342bb909d0d66127c0a981eb00463b8c14b89be802300e4002400d800200141b080172626282411f845b1e0e05a403a927f001a00dc0b991f2801b000400283611e0e116c03a816924fe4c4c28486610775001e51c83e1149d0016003800d0022000c0c38005008e3b6c7378033034207440148775035631b41f08a46800b00040978011000e04cc0408187001a000c1e7802f0e7e1a4401d8015007e074402880050d2e029c3d7803d01f2119c39382e900e61db401382f503ce041c241403d80ca061a01dc001000e0044017800d0e7e061c00183cf06c23d1c21d886b10d21a5c3d7803b08ce4a94392403b8002001c53780f8805f0004003818700060f3c00c83611e8e048c81b843b17724a5a008c00d0006004476d802f008d00ce023950307c20882008c001000e003400183cf0412015c080862925f64bbc0ae865b111e15dc09191b9002a03840a9942d07750036008800d000e061c13b8003006600ec7468061007a00fc022800f0ce234fc4ce4045800202640e7403f859e0f640e0403d800e061c8eb80c503e6517c8568fc1207a2cac34f8201018100ee000800700660044006818704ee000c1e7812f00760434099803d017a017c018814d00ba056c5958bb520de2d34286403d8002001c0198003079e003401d8011021a061c0d081d1007a010c2a180790dca0b243b5865b0f5e02a201ec4d300d2086a01dc001020218a497d92ef011a00f42bb8843213a333c35984f113ca07ac0824033800200440068007030e000c00c8061006604340d0814703a100ce00087350c4e00fc3b28c01238e068a008c001001a001c0c38361251e4b0421d88690f5e4a94038400d800e000c006801102320f640b64011801a004400381af0002015439c86e1030e3a345b9801306c215f403a8871006618bc04d80dc806700041b0857d030e068c057807e803f058401b40118002001c0c3800d02da188c5b98013035e2cac27b8361074a09dc2be80750afe00ec08a80f919de0d241be892d002201740ba81350da6379c8618c490df900467e0801118d9004e34d8191036100360068007025e061c0d78119088221ac5c9869f0d4207bc08a8b7301a203e2006c00106c2001c08d818700060f3c7a380450876023443481750342020c0d740078002000c00f8013002a3b6c00c8007079e119c09784b5297200cc0868051001a1a5c34f80590fae027c2a58266806700040018015079e3b6c23381010c524bec9778e83007a196c44787e31d462d2200ac01b07ae01ba009c0010006007c0098061000e0f3c04783470e6600cc02a80b9261605fc029862f001e024c00a809d0c1a4bf4048409da24202ec60d409389e6181c8e18870812318bc74689910c1a21c4278928d02b2074c97f405380020244029809d188d0246000873300a6210c84e8c0f09e200543078819039a2fea029c00101320d1c39981a300a61c7c42240538002012c8f38833012a15742b985150bf9012e3f085bf106500ce0008003003e004c00389b5068e1ccc27580330096210c5e58c0f2ada1ebc40c8b9d01262642025c0010006003c275806100960244029809d83aa024e0e48bfa8123000404e92192741012e025899080c301bc1ec80628097226c27580850096014c8e186ac80a71f8c4de404b913602148e186a880270004003801f0236012c0868013053a04ec55d89711d41004e000873300060f3c04780530026018484e40538242450404887e31d0d004e000811b025e000c1e7808f04ee014c009806f017a017c018814d172621ac10386970d4202243078adb10de135445191e2811f000412f92a680a700041a3811b0e6602e400183cf00a61f8c8f3863480a7014c030c4f11c6a479a029c00101e603546fd87fc8097000408d811d03dd007e0038003009602cc5468053006a26cc5448a53003e2a8c1f08123093606e2029c00700060f3c0598053008e001c059800300960f3c0298e6f00c218bc006808f08764a94713886a811f00041b083c719ee2e3c04d826b0251018600180070096071a029c00106c23d1c6eb85f7024610ec43586972505012e00083cf036d011e00d83e100c500be0008361079e47bc07694e11499001e0038047006200dc001802f00c60f8400d86d307b201bc01a8013029e34ec5958349014a24b4025819d024d012e0008007000600bc03183d900de0f8400d80370da600d469d8013165602941b083cf034601e43cb80930afa361403a87af011d)) (q (ReplayFast.packedGroup 6 0x2e00380090002077c01a4009800e00040048509006a000c02e80171612042a004c0370a12000c002808102c210ec03980251c12121c242801509c90006000800b000e002409c80890006129c00e801b002601bc0038035000a018c04581ad1b0a1a6c5c9807d19e20042009c045000500463cf87cb08920dcc2c987d5042d000600580090001002e01c800b000e002401a80d91b09002e00380090a1200d406c8003006e002c00d804523e6092c037400b8006001c0048509006a036400b801500ea013400c867f00ae14fc18940098006005c5848007007e006c01b8003008a01bc1258005008e002c01c80351006018c04583f900ee2f4c4a9805506e60d7c5ab88fb1fd6012434d8b93048a137440b80088017002c0014007800e0044284400f88aa01cc007806b013e0082007c017002a014c4224007800e003c0098b490052199c0114029801e004c5a480070cb6061c07f88d101bd007e0028003138a0714014941d00d6007a011ce0f153d003e0088013001e0006001800500460254021811316be1b9c000401180260552003c02b000e02144268b49002203fa003c02b000e000a015c00f0026021400180c71bf6008e00b8043013e02543738181008100760018005002e1ccc026834700a2012c0ab802f0835004e001800f002e2c22007c00f003a004c28480231bf600144aa802b0f0a2cba013cd411a3a01fa011c03b0006004c00b84551a3a350411b8098803b00e4009c00f003a2dcc011805b0026061a011c01d0076009c08a8003007a03dc32d884f000a212caab800302da187404081bf1fd2046469f802280b70014311816c804f000c00b803d00ce03ec07b87750d0601ec6a082c502ae028c7a9401d80060074003c007000a39bc01580a0803b00ec001804516e60fe4003806500d2212c42787750f1e00740c580710c4e016c0134071800a3b6c00183f910961e3c00e819703221b3c74c8a3d152e13f470a40698006198400340658006001c01d8b7307f21844013865b1096213c3ba80650f1e062c00e4065800a000c746805b837601e42b6857718e601c2022c1c500d60192013c0030bea17e40138aef008a3ae4166805b1ff90116048808700f60b1445b403b808a00ec0018005002e005402c941d003100ae333802b109500ee0018045052200ec6a1808500060fe4425867b0cf22dcc0f8884c8077000c02282910076470c033c003007a359c07b403d88a20b2c039403b800601141488005007639bc015c5cd0cce000c1fc884f0bca0bac015856500cd00ee001803b008a0a4400280072aae05b408c80f11a7e18740788fe90046213a01dc015002e076401e81bd089e00ec40f89c51f121c64084857701ed00ce00b88450a12005403a80390066016404b86ef1b6e0422022c0451a86020c0018d5900d100fe0018017009a1e5c01f4083810a01160018017108a1bac3768083008a01fa017ce09005d0156352844910d500fe001803f000a005c00a834700ea013403f80970126370487b84c70a8212ac13a871909c6055c02a808d1d220aaa020c04103ae233a051c6ed065d00062678000813f034c000409d913a000204dc47f000102663aa8000812f13ec000409586ca0002049c511000102463c58000811b2fa40004087995a0002041d333000101fe0fb800080eb281c0004073a33a0002038cc51000101a6058800080cb4edc000405b8e22000202ccb950001015e04a800080a71c74000405181320002026c1a3000101166e78000808735b40004041ab46000201fc707000100f6a898000803b0074430403ba3460002019cedd000100c65ff8000805f2fec000402987c60002013c1030001009656e800080430e84000401f8746000200cc39d0001005e1b18000802b0fbc0004011803a1b54425819f00060fe4856931b03c9001600080190006001400a8017002200d49ff805f00ba0fe40408021003e01ba00cc0010006001400a8017002200d49ff805f00ba006c04583f106c6020430a801f26e60064037810b226e00c45f18fcd01ee0df432d82f0802f00041f88509172a11548ce806b09ca0e8c24080fd03d222e2008c001000a005400193ff025e0fe4040801f0032043400b80250052009c00080030022532c23f401196e619c400840299526529469f4025803a000c1fc899b148e2a2c09b8a9f0f1a1e148eb86771166213200fc00107e2113c24184e503890056000800327fe046c14880250062005432c8508802b000400193ff0522046c012814d000a0334000803500064ffc08d803100ba022c13b83f1025e06540cc8015003d0096000800327fe0a4408d8005025e009428480279b62016a012c001000a046c00193ff05220fe43488017004a025c00a40258002000c9ff811b000a1a440c382910ce231b496e916d109e04643c28023803a19c4259800307f22ac4020807706bd0056000804308fd0046427884b05d6000c1fc878f097a0092002c00100064ffc1f880050022006c02f8023029a0054000803100be06740068089030a326410c83a301ae3ebc2f585cf0ba219cc28e40238002000c8b6801880230004001866d27fe04bc008801500060fe400b800d00462d444cd40238936021a00bc01d010a2d243b490ad294a067ca4586d50b66457445940158002000c9ff869080230004001800507e2) (q (ReplayFast.packedGroup 4 0x14031861d1382002c02e85cd0116000c1fc800f001a022403680c5025a033463e8f2500de07d425b8c1506b2277c1c9851d05c2228c027880f0f6a1edc1b9865d2621003600380010012003400180590282058c34b81a8801b001c000800b00ba00240068036801f173430e89a6801b000c00b845508320abc5ba800500060164a0e8455002e009c044400b80720026003803500060fe400480890016017409680cd02f655f467088f91cc9002e0038009011200d400280630002017c30e808b00060fe407180070002017c00480891932200c0058035000a018c30e808b000600340378be300fa030c49d800f00361e7c144867303c6039430d840e801f005c3998015005a023c373803103020272006c0030292007a004c0070002017c0048003007a002c01a801702fa026c09880f68017001c01a80370016002404480d9000e1b4c01a800100be022c00183f91ce247cc6bf8b53031a1a8453f400b800e00dc36980350002017c045800307f201740d8817502c21c240e1858d1bce34ec53f89c68013200c3a08007006a0014031800100be18742dd800c8003000c00b800b001e000400380350016002400180171b0a05e458480888017000c005845500e6001c01b86d30002005c008801b008a01ac0378d05013205ca008c0330005) (ReplayFast.packedGroup 0 0x9000a001c0018001008e045c030400180121424003800100be))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2422890 : (runProg 6 (evenMask 217) (s2422890,get4 s2422890 0) p2422890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h50 h52 h58 h59 h60 h61 h64 h94 h96 h105 h107 h114 h122 h123 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2422890 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3986,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1434,(R u107 Z2203 107)⟩,⟨⟨(R u7 Z287 7),(R (R Z3263 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z4084,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 (R Z1634 u94 94) 96),Z2361⟩,⟨⟨Z463,Z3548,Z463,Z463⟩,(R u7 Z1118 7),Z1814,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z625,Z3902,Z625,Z625⟩,Z1280,(R u7 Z1962 7),Z2761⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2892,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z852 50),Z4012,(R u50 Z852 50),(R u50 Z852 50)⟩,(R Z1480 u125 125),(R u48 Z2241 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z996,Z4121,Z996,Z996⟩,(R u65 Z1673 65),(R u48 Z2392 48)⟩,⟨⟨(R u107 Z507 107),Z3639,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u71 Z1153 71),Z1846,Z2636⟩,⟨⟨(R Z656 u142 142),Z3922,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1320 u94 94) u122 122),(R u71 Z2002 71),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z4033,Z899,Z899⟩,Z1547,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),Z3388,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1035,Z4167,Z1035,Z1035⟩,Z1715,(R u48 Z2446 48)⟩,⟨⟨Z555,Z3697,Z555,Z555⟩,(R u96 Z1200 96),Z1884,Z2700⟩,⟨⟨(R u7 Z704 7),Z3944,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1362,Z2043,Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3210 u94 94) u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z929,Z4058,Z929,Z929⟩,Z1571,(R u48 Z2332 48)⟩,⟨⟨Z431,Z3488,Z431,Z431⟩,(R u6 Z1069 6),Z1773,(R u57 Z2505 57)⟩,⟨⟨Z579,Z3818,Z579,Z579⟩,(R u121 Z1246 121),(R u6 Z1921 6),Z2736⟩,⟨⟨(R u48 Z746 48),Z3968,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u60 Z1395 60),Z2130,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2869,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z826 65),Z3992,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1450 u61 61) u157 157),(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u7 Z296 7),(R u96 Z3305 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z4089,Z978,Z978⟩,(R u96 Z1638 96),Z2372⟩,⟨⟨Z471,Z3601,Z471,Z471⟩,(R u7 Z1126 7),(R (R Z1823 u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z632 u69 69),Z3906,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1973 7),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2900,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u50 Z860 50),Z4016,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1490,(R u107 Z2253 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3357,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1001,Z4136,Z1001,Z1001⟩,(R u65 Z1685 65),(R u107 Z2419 107)⟩,⟨⟨(R u107 Z516 107),Z3645,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1163,Z1850,Z2643⟩,⟨⟨(R u70 Z670 70),Z3930,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1333,Z2011,Z2803⟩⟩,⟨⟨⟨Z161,Z3178,Z161,Z161⟩,⟨Z905,Z4039,Z905,Z905⟩,Z1553,Z2306⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1043,Z1730,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z560,Z3706,Z560,Z560⟩,Z1212,Z1892,Z2707⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1372 u123 123),(R Z2062 u112 112),Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z4063,Z937,Z937⟩,Z1576,Z2336⟩,⟨⟨Z440,Z3498,Z440,Z440⟩,(R u6 Z1076 6),Z1778,(R u121 Z2529 121)⟩,⟨⟨Z596,Z3824,Z596,Z596⟩,(R u121 Z1255 121),(R u70 Z1935 70),Z2745⟩,⟨⟨(R u96 Z771 96),Z3972,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1406 96),(R (R Z2141 u58 58) u170 170),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2883 u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z834 65),Z3998,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1454 u61 61) u157 157),Z2223⟩,⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z4108,Z982,Z982⟩,(R u1 Z1647 1),(R Z2378 u112 112)⟩,⟨⟨Z477,Z3608,Z477,Z477⟩,(R Z1132 u151 151),Z1833,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3910,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1297,(R u7 Z1978 7),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2907,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z4021,Z873,Z873⟩,(R Z1502 u32 32),Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1013,Z4154,Z1013,Z1013⟩,(R u50 Z1696 50),Z2424⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,(R Z1187 u32 32),Z1866,Z2679⟩,⟨⟨Z686,Z3936,Z686,Z686⟩,(R (R Z1345 u59 59) u155 155),(R u48 Z2019 48),Z2807⟩⟩,⟨⟨⟨Z187,(R (R (R Z3183 u58 58) u61 61) u190 190),Z187,Z187⟩,⟨Z916,Z4046,Z916,Z916⟩,(R u96 Z1562 96),(R Z2324 u105 105)⟩,⟨⟨(R u65 Z408 65),Z3427,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1053 u69 69),(R Z1744 u114 114),Z2488⟩,⟨⟨Z564,Z3752,Z564,Z564⟩,(R u57 Z1225 57),(R Z1902 u69 69),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z726 71),Z3952,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1377,(R u57 Z2074 57),Z2829⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3246,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z947,Z4071,Z947,Z947⟩,(R u96 Z1618 96),(R u48 Z2341 48)⟩,⟨⟨Z448,Z3517,Z448,Z448⟩,(R u70 Z1093 70),(R u107 Z1786 107),(R u50 Z2547 50)⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,(R u121 Z1261 121),(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3978,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1413 96),Z2158,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2887,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z4006,Z845,Z845⟩,(R (R Z1476 u94 94) u125 125),(R u60 Z2237 60)⟩,⟨⟨(R u71 Z310 71),Z3323,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z4114,Z990,Z990⟩,(R u1 Z1655 1),(R u48 Z2384 48)⟩,⟨⟨(R Z500 u43 43),Z3613,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1146 71),Z1839,Z2627⟩,⟨⟨(R u6 Z648 6),Z3916,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1316 u94 94),(R u71 Z1994 71),Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z895 u114 114),Z4028,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1507 u32 32),Z2283⟩,⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1027 u5 5),Z4160,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,(R u48 Z2436 48)⟩,⟨⟨(R Z551 u140 140),Z3670,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1193,Z1879,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u7 Z697 7),Z3940,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1351,(R u48 Z2028 48),Z2811⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,Z4051,Z924,Z924⟩,(R u96 Z1566 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,(R u6 Z1060 6),Z1752,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z575,Z3811,Z575,Z575⟩,(R u57 Z1232 57),(R u6 Z1914 6),Z2729⟩,⟨⟨(R u71 Z732 71),Z3958,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u60 Z1385 60),Z2117,Z2834⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3259 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z4076,Z952,Z952⟩,(R u96 Z1623 96),Z2346⟩,⟨⟨Z454,Z3525,Z454,Z454⟩,(R Z1105 u94 94),Z1800,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z616,Z3898,Z616,Z616⟩,Z1272,(R u70 Z1950 70),Z2755⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1428,(R (R Z2166 u105 105) u122 122),Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z814 u145 145),Z3987,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1439,(R u107 Z2205 107)⟩,⟨⟨(R u7 Z293 7),Z3292,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4085,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 (R Z1635 u94 94) 96),Z2362⟩,⟨⟨Z466,Z3550,Z466,Z466⟩,(R u7 Z1120 7),(R (R Z1820 u52 52) u164 164),Z2594⟩,⟨⟨(R Z627 u69 69),Z3903,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1283,(R u7 Z1965 7),Z2762⟩⟩,⟨⟨⟨Z35,Z2896,Z35,Z35⟩,⟨(R u50 Z854 50),Z4013,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1486,(R u60 (R u48 Z2242 48) 60)⟩,⟨⟨Z315,Z3351,Z315,Z315⟩,⟨Z998,Z4122,Z998,Z998⟩,(R u65 Z1676 65),Z2396⟩,⟨⟨(R u107 Z510 107),Z3641,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u71 Z1155 71),Z1847,Z2639⟩,⟨⟨(R u70 Z661 70),Z3927,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1321 u94 94) u122 122),(R u71 Z2003 71),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z4034,Z900,Z900⟩,Z1549,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z385 1),Z3390,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1037,Z1720,(R u48 Z2450 48)⟩,⟨⟨Z556,Z3699,Z556,Z556⟩,Z1202,Z1886,Z2703⟩,⟨⟨(R u7 Z706 7),Z3945,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1365,Z2049,Z2817⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3211,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z4059,Z931,Z931⟩,Z1572,(R u48 Z2333 48)⟩,⟨⟨Z433,Z3489,Z433,Z433⟩,(R u6 Z1071 6),(R u107 Z1774 107),(R u57 Z2506 57)⟩,⟨⟨Z580,Z3820,Z580,Z580⟩,(R u121 Z1249 121),(R u6 Z1923 6),Z2738⟩,⟨⟨(R u48 Z752 48),Z3969,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1402 96),Z2135,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z828 65),Z3993,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1451 u61 61) u157 157),(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z297 7),(R (R Z3311 u112 112) u124 124),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z4102,Z979,Z979⟩,(R u96 (R Z1639 u94 94) 96),Z2374⟩,⟨⟨Z472,Z3602,Z472,Z472⟩,(R u7 Z1127 7),(R (R Z1824 u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z633,Z3907,Z633,Z633⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1974 7),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2902,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u50 Z863 50),Z4017,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1491,(R u107 Z2258 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3359,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1002,Z4138,Z1002,Z1002⟩,(R Z1687 u105 105),(R u107 Z2420 107)⟩,⟨⟨(R u107 Z519 107),Z3647,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1170,Z1851,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3931,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1336,(R u48 Z2013 48),(R Z2804 u114 114)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z162,Z162⟩,⟨Z907,Z4042,Z907,Z907⟩,(R Z1555 u32 32),Z2311⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1045,Z1741,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z561,Z3742,Z561,Z561⟩,Z1216,Z1895,Z2712⟩,⟨⟨(R u71 Z720 71),Z3949,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1373 u123 123),(R Z2063 u112 112),Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z939,Z4065,Z939,Z939⟩,Z1578,Z2337⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,(R u6 Z1077 6),(R u107 Z1780 107),(R u121 Z2531 121)⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,(R u121 Z1257 121),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨(R u96 Z777 96),Z3975,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1407 96),(R (R Z2143 u58 58) u170 170),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z4003,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1465,(R u48 Z2234 48)⟩,⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z4109,Z984,Z984⟩,(R u1 Z1649 1),(R Z2379 u112 112)⟩,⟨⟨Z480,Z3609,Z480,Z480⟩,(R u71 Z1139 71),Z1835,Z2623⟩,⟨⟨(R u6 Z642 6),Z3911,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1298,(R u71 Z1988 71),Z2777⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2908,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z4023,Z876,Z876⟩,(R Z1503 u32 32),Z2277⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1019,Z4156,Z1019,Z1019⟩,Z1698,(R u107 Z2425 107)⟩,⟨⟨Z532,Z3665,Z532,Z532⟩,(R Z1189 u32 32),Z1869,Z2680⟩,⟨⟨(R u7 Z691 7),Z3937,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1346 u59 59) u155 155),(R u48 Z2022 48),Z2808⟩⟩,⟨⟨⟨Z188,(R (R (R Z3184 u58 58) u64 64) u190 190),Z188,Z188⟩,⟨Z919,Z4047,Z919,Z919⟩,(R u96 Z1563 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z411 65),Z3441,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1055 u69 69),(R Z1745 u114 114),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z566,Z3756,Z566,Z566⟩,(R u57 Z1226 57),Z1905,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z727 71),Z3955,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1378,(R u57 Z2081 57),Z2830⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3247,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z948,Z4072,Z948,Z948⟩,(R u96 Z1620 96),(R u48 Z2342 48)⟩,⟨⟨Z450,Z3519,Z450,Z450⟩,(R u70 Z1095 70),(R u107 Z1789 107),(R u50 Z2548 50)⟩,⟨⟨Z610,Z3895,Z610,Z610⟩,Z1263,(R u70 Z1946 70),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1415,Z2161,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2889,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z846,Z4007,Z846,Z846⟩,(R (R Z1477 u94 94) u125 125),Z2238⟩,⟨⟨(R u71 Z311 71),Z3325,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4117,Z992,Z992⟩,(R u1 Z1658 1),(R u48 Z2385 48)⟩,⟨⟨Z501,Z3632,Z501,Z501⟩,(R u71 Z1148 71),Z1841,Z2630⟩,⟨⟨(R u6 Z650 6),Z3917,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1317 u94 94) u122 122),(R u71 Z1997 71),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z896 u114 114),Z4030,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1534,Z2289⟩,⟨⟨(R u1 Z376 1),Z3384,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1028 u5 5),Z4161,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u50 Z1705 50),(R u48 Z2437 48)⟩,⟨⟨(R Z552 u140 140),Z3689,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u96 Z1194 96),Z1880,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u7 Z700 7),Z3941,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1353,Z2034,Z2812⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z4052,Z925,Z925⟩,(R u96 Z1567 96),Z2329⟩,⟨⟨Z425,Z3469,Z425,Z425⟩,(R u6 Z1063 6),Z1758,(R u57 Z2499 57)⟩,⟨⟨Z576,Z3813,Z576,Z576⟩,(R u57 Z1234 57),(R u6 Z1915 6),Z2730⟩,⟨⟨Z735,Z3961,Z735,Z735⟩,Z1389,Z2122,Z2835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z963,Z4078,Z963,Z963⟩,(R u96 Z1631 96),Z2348⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,Z1110,Z1803,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z618,Z3899,Z618,Z618⟩,Z1274,(R u70 Z1951 70),(R u50 Z2758 50)⟩,⟨⟨(R u1 Z806 1),Z3983,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1430,(R (R Z2167 u105 105) u122 122),Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1440,(R u107 Z2214 107)⟩,⟨⟨(R u7 Z294 7),(R u96 Z3294 96),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4086,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 (R Z1636 u94 94) 96),Z2363⟩,⟨⟨Z468,Z3559,Z468,Z468⟩,(R u7 Z1122 7),(R Z1821 u164 164),Z2607⟩,⟨⟨(R Z628 u69 69),Z3904,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1286,(R u7 Z1967 7),(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2898,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z4014,Z856,Z856⟩,Z1487,(R u60 Z2243 60)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z999,Z4134,Z999,Z999⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨Z512,Z3642,Z512,Z512⟩,(R u71 Z1156 71),Z1848,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3928,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1322,(R u71 Z2004 71),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z4036,Z902,Z902⟩,Z1550,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z386 1),Z3413,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1039,Z1721,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z557,Z3701,Z557,Z557⟩,(R u96 Z1204 96),Z1889,Z2704⟩,⟨⟨(R Z709 u143 143),Z3946,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1370 u123 123),(R Z2059 u112 112),Z2818⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3231,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z933,Z4061,Z933,Z933⟩,Z1573,Z2334⟩,⟨⟨Z434,Z3491,Z434,Z434⟩,(R u6 Z1073 6),Z1775,(R u121 Z2525 121)⟩,⟨⟨Z587,Z3821,Z587,Z587⟩,(R u121 Z1251 121),(R u6 Z1924 6),Z2739⟩,⟨⟨(R Z760 u32 32),Z3970,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1403,(R (R Z2138 u58 58) u170 170),Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3994,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1452 u61 61) u157 157),(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z4104,Z980,Z980⟩,Z1640,(R Z2376 u112 112)⟩,⟨⟨Z473,Z3603,Z473,Z473⟩,(R u7 Z1129 7),(R (R Z1825 u52 52) u164 164),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3908,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1976 7),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2903,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z4018,Z866,Z866⟩,Z1499,Z2264⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1003,Z4139,Z1003,Z1003⟩,Z1693,(R u107 Z2421 107)⟩,⟨⟨Z521,Z3651,Z521,Z521⟩,Z1176,Z1852,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3932,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1339,(R u48 Z2016 48),(R Z2805 u114 114)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z163,Z163⟩,⟨Z911,Z4043,Z911,Z911⟩,(R Z1558 u32 32),Z2317⟩,⟨⟨(R u65 Z402 65),Z3424,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1048,(R Z1742 u114 114),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z562,Z3743,Z562,Z562⟩,(R u57 Z1220 57),(R Z1900 u69 69),Z2713⟩,⟨⟨(R u71 Z721 71),Z3950,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1374 u123 123),(R u57 Z2070 57),Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z942,Z4066,Z942,Z942⟩,Z1579,Z2339⟩,⟨⟨Z443,Z3501,Z443,Z443⟩,(R u70 Z1086 70),(R u107 Z1783 107),(R u121 Z2532 121)⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1258 121),(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨⟨(R Z787 u112 112),Z3976,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1409,Z2154,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z837 65),Z4004,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1468,(R u60 (R u48 Z2235 48) 60)⟩,⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z4111,Z986,Z986⟩,(R u1 Z1650 1),(R Z2381 u112 112)⟩,⟨⟨Z486,Z3610,Z486,Z486⟩,(R u71 Z1142 71),Z1836,Z2624⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1303,(R u71 Z1991 71),Z2781⟩⟩,⟨⟨⟨Z88,Z2909,Z88,Z88⟩,⟨Z882,Z4026,Z882,Z882⟩,(R Z1504 u32 32),Z2278⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨Z1022,Z4157,Z1022,Z1022⟩,(R u50 Z1699 50),(R u107 Z2427 107)⟩,⟨⟨Z538,Z3666,Z538,Z538⟩,Z1190,(R Z1874 u5 5),Z2683⟩,⟨⟨(R u7 Z694 7),Z3938,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1347 u59 59) u155 155),Z2023,Z2809⟩⟩,⟨⟨⟨Z189,Z3198,Z189,Z189⟩,⟨Z921,Z4048,Z921,Z921⟩,(R u96 Z1564 96),(R Z2326 u125 125)⟩,⟨⟨(R Z417 u105 105),Z3443,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1056 u69 69),Z1746,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z569,Z3757,Z569,Z569⟩,(R u57 Z1229 57),(R u6 Z1909 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z729 71),Z3956,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u60 Z1379 60),(R u57 Z2083 57),Z2832⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,Z4073,Z950,Z950⟩,(R u96 Z1621 96),(R u48 Z2343 48)⟩,⟨⟨Z451,Z3521,Z451,Z451⟩,(R u70 Z1099 70),Z1795,(R u50 Z2551 50)⟩,⟨⟨Z612,Z3896,Z612,Z612⟩,Z1269,(R u70 Z1947 70),Z2753⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1418 96),(R (R Z2164 u105 105) u122 122),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2890,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z4008,Z847,Z847⟩,(R (R Z1478 u94 94) u125 125),(R u60 Z2239 60)⟩,⟨⟨(R u71 Z312 71),Z3326,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z4118,Z993,Z993⟩,(R u1 Z1659 1),(R u48 Z2386 48)⟩,⟨⟨(R u107 Z504 107),Z3633,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1150 71),Z1842,Z2632⟩,⟨⟨(R u6 Z651 6),Z3918,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1318 u94 94) u122 122),(R u71 Z1999 71),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z897 u114 114),Z4031,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1545,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z377 1),Z3385,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z4163,Z1032,Z1032⟩,(R u50 Z1707 50),(R u48 Z2439 48)⟩,⟨⟨(R Z553 u140 140),Z3690,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1196,Z1881,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u7 Z701 7),Z3942,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1356,Z2038,Z2813⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3208 u94 94) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z4054,Z926,Z926⟩,(R u96 Z1569 96),(R u48 Z2330 48)⟩,⟨⟨Z427,Z3470,Z427,Z427⟩,(R u6 Z1065 6),(R Z1768 u43 43),(R u57 Z2502 57)⟩,⟨⟨Z577,Z3816,Z577,Z577⟩,(R u57 Z1235 57),(R u6 Z1918 6),Z2732⟩,⟨⟨Z739,Z3962,Z739,Z739⟩,(R u60 Z1390 60),Z2124,Z2836⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3261 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z965,Z4079,Z965,Z965⟩,(R u96 Z1632 96),Z2354⟩,⟨⟨Z459,Z3546,Z459,Z459⟩,(R u7 Z1113 7),Z1806,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z619,Z3900,Z619,Z619⟩,Z1275,Z1952,(R u50 Z2759 50)⟩,⟨⟨(R u1 Z808 1),Z3984,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1431,(R (R Z2168 u105 105) u122 122),Z2856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3991,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1442,(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨(R u7 Z295 7),(R u96 Z3299 96),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4088,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 (R Z1637 u94 94) 96),Z2365⟩,⟨⟨Z469,Z3598,Z469,Z469⟩,(R u7 Z1124 7),(R (R Z1822 u52 52) u164 164),Z2613⟩,⟨⟨(R Z630 u69 69),Z3905,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1968 7),(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2899,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 Z858 50),Z4015,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1488,(R u107 Z2251 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1000,Z4135,Z1000,Z1000⟩,(R u65 Z1682 65),(R Z2408 u43 43)⟩,⟨⟨(R u107 Z513 107),Z3644,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1158,Z1849,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3929,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1327,Z2005,(R Z2802 u114 114)⟩⟩,⟨⟨⟨Z141,Z3158,Z141,Z141⟩,⟨Z903,Z4037,Z903,Z903⟩,Z1552,Z2304⟩,⟨⟨(R Z391 u137 137),Z3415,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1041,Z1724,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨Z558,Z3703,Z558,Z558⟩,(R u96 Z1207 96),Z1890,Z2706⟩,⟨⟨(R u71 Z714 71),Z3947,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1371 u123 123),(R Z2061 u112 112),Z2819⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z4062,Z935,Z935⟩,Z1575,Z2335⟩,⟨⟨Z437,Z3495,Z437,Z437⟩,(R u6 Z1074 6),(R u107 Z1777 107),(R u121 Z2528 121)⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R u121 Z1252 121),(R u6 Z1925 6),Z2742⟩,⟨⟨(R u96 Z768 96),Z3971,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1404,(R (R Z2140 u58 58) u170 170),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z832 65),Z3997,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1453 u61 61) u157 157),(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z4107,Z981,Z981⟩,(R u1 Z1644 1),(R Z2377 u112 112)⟩,⟨⟨Z474,Z3606,Z474,Z474⟩,(R u7 Z1130 7),Z1828,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3909,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1977 7),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2906,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z4020,Z872,Z872⟩,Z1500,(R (R Z2275 u112 112) u124 124)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z4153,Z1004,Z1004⟩,Z1695,Z2422⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,(R Z1184 u32 32),Z1860,(R Z2646 u123 123)⟩,⟨⟨(R Z682 u94 94),Z3935,(R Z682 u94 94),(R Z682 u94 94)⟩,(R (R Z1344 u59 59) u155 155),Z2017,Z2806⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z164,Z164⟩,⟨Z913,Z4044,Z913,Z913⟩,(R u96 Z1561 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1051 u69 69),(R Z1743 u114 114),(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z563,Z3749,Z563,Z563⟩,(R u57 Z1223 57),(R Z1901 u69 69),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),Z3951,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1375,(R u57 Z2072 57),Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3245,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z4068,Z945,Z945⟩,Z1586,(R u48 Z2340 48)⟩,⟨⟨Z446,Z3505,Z446,Z446⟩,(R u70 Z1089 70),Z1784,(R Z2537 u114 114)⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1260 121),(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨Z792,Z3977,Z792,Z792⟩,(R u96 Z1412 96),Z2156,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z840,Z4005,Z840,Z840⟩,Z1471,(R u48 Z2236 48)⟩,⟨⟨(R u71 Z309 71),Z3322,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z4112,Z989,Z989⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨(R Z496 u43 43),Z3611,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1144 71),Z1837,Z2626⟩,⟨⟨(R u6 Z647 6),Z3915,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1309,(R u71 Z1993 71),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z894 u114 114),Z4027,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1505 u32 32),Z2281⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z4158,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 Z1701 50),(R Z2432 u112 112)⟩,⟨⟨(R Z550 u140 140),Z3668,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u96 Z1191 96),(R Z1875 u5 5),Z2692⟩,⟨⟨(R u7 Z695 7),Z3939,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1348 u59 59) u155 155),(R u48 Z2025 48),Z2810⟩⟩,⟨⟨⟨Z190,(R (R Z3205 u122 122) u125 125),Z190,Z190⟩,⟨Z923,Z4049,Z923,Z923⟩,(R u96 Z1565 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,Z3445,Z421,Z421⟩,Z1057,Z1749,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,(R u57 Z1231 57),(R u6 Z1912 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z3957,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1384 60),(R Z2086 u43 43),Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3258 u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z4075,Z951,Z951⟩,(R u96 Z1622 96),(R u48 Z2345 48)⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,(R u70 Z1102 70),Z1799,(R u50 Z2560 50)⟩,⟨⟨Z613,Z3897,Z613,Z613⟩,Z1271,(R u70 Z1949 70),(R u50 Z2754 50)⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1425 u124 124),(R Z2165 u105 105),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2891,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z849 50),Z4011,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R Z1479 u94 94) u125 125),(R u60 (R u48 Z2240 48) 60)⟩,⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z4119,Z995,Z995⟩,(R u65 Z1670 65),(R u48 Z2390 48)⟩,⟨⟨Z506,Z3635,Z506,Z506⟩,(R u71 Z1152 71),Z1845,Z2633⟩,⟨⟨(R u6 Z653 6),Z3921,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z4032,Z898,Z898⟩,Z1546,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1034,Z4164,Z1034,Z1034⟩,(R u50 Z1710 50),(R u48 Z2444 48)⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,(R u96 Z1198 96),Z1883,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u7 Z703 7),Z3943,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1360,Z2040,Z2814⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z4057,Z928,Z928⟩,(R u96 Z1570 96),(R u48 Z2331 48)⟩,⟨⟨Z428,Z3472,Z428,Z428⟩,(R u6 Z1067 6),(R Z1772 u43 43),(R u57 Z2503 57)⟩,⟨⟨Z578,Z3817,Z578,Z578⟩,Z1237,(R u6 Z1920 6),Z2733⟩,⟨⟨(R u48 Z743 48),Z3967,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u60 Z1391 60),Z2126,Z2837⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3262 u123 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z972 u148 148),Z4081,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1633 96),Z2360⟩,⟨⟨Z460,Z3547,Z460,Z460⟩,(R u7 Z1116 7),Z1812,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z622,Z3901,Z622,Z622⟩,Z1277,Z1958,(R u50 Z2760 50)⟩,⟨⟨(R u1 Z809 1),Z3985,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1433,(R u107 Z2201 107),Z2857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2422890 ok2422890)
