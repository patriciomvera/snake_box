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
private def s2420996 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119858042454056) (lf 286725) (lf 286725)) (lf 95668720124038) (lf 129206375243971) (lf 69826438324303)) (node (lf 647199) (lf 4228243499) (lf 5704933395) (lf 3350935)) (node (lf 10268893331) (lf 279253416822489110) (lf 8389369947) (lf 3293515)) (node (lf 6375596055) (lf 5570601027) (lf 60480052543558) (lf 12080701492))) (node (node (node (lf 1089541) (lf 12482723894) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 7315628109) (lf 62129789829200)) (node (lf 663569) (lf 62125695688745) (lf 121510330671253) (lf 3326223)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 121510733455517) (lf 3342701)) (node (lf 2214830105) (lf 5704851525) (lf 495455339820105770) (lf 16107233392))) (node (node (node (lf 1368199) (lf 12483280954) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 7449747535) (lf 679987)) (node (lf 10403111059) (lf 3959857203) (lf 5973385289) (lf 3309861)) (node (lf 120407194820755) (lf 68723570860061) (lf 14967070927) (lf 10201636888)) (node (lf 1351717) (lf 12027736546106338197510) (lf 68726792478765) (lf 13422960712))) (node (node (node (lf 630829) (lf 131956025983066) (lf 630829) (lf 630829)) (lf 4094009381) (lf 1712209) (lf 69826438225983)) (node (lf 117108257235091) (lf 252230719546621972) (lf 423388948615282714) (lf 3211583)) (node (lf 6241624093) (lf 12819325087) (lf 6913024067) (lf 1089638)) (node (lf 810742502000967812) (lf 128107668906181) (lf 1080994218401956012) (lf 98966247473176)))) (node (node (node (node (lf 548899) (lf 138549740404776) (lf 548899) (lf 548899)) (lf 31338833158153) (lf 129207314800843) (lf 110620845065368920025317422)) (node (lf 1695889) (lf 7449600047) (lf 1744981) (lf 3326217)) (node (lf 1253401) (lf 3825655849) (lf 51133398294557) (lf 3342673)) (node (lf 12819112095) (lf 6644392003) (lf 132506789159081) (lf 12483354682))) (node (node (node (lf 565253) (lf 835638) (lf 565253) (lf 565253)) (lf 8560118009301034107016) (lf 15906480331) (lf 141303419363561)) (node (lf 1712273) (lf 11216124826914660876304) (lf 118761551593620) (lf 3162391)) (node (lf 1269787) (lf 279256166205636634) (lf 139103053717661) (lf 3309935)) (node (lf 725166411895472272) (lf 117111478853827) (lf 131407411765419) (lf 1106046))) (node (node (node (lf 79791760533807327459983364) (lf 128656283091016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 7449731143) (lf 8389492828)) (node (lf 46730922074131) (lf 3691405347) (lf 729113) (lf 3162411)) (node (lf 981871590655615122) (lf 11658900734477227884572) (lf 6376104017) (lf 12080685108)) (node (lf 3557072931) (lf 927851487757353094) (lf 68727060930637) (lf 14630920282))) (node (node (node (lf 1679505) (lf 16107044966) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 5436448841) (lf 69826371108926)) (node (lf 99516339658901) (lf 12349513876) (lf 122610379350219) (lf 3178821)) (node (lf 10805813397) (lf 17248542897) (lf 7315677253) (lf 16107217008)) (node (lf 56627600613411) (lf 8560262138234951729288) (lf 62129856929895) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 109963242962996) (lf 1597573) (lf 1597573)) (lf 252227970163589128) (lf 1053962173398221003) (lf 132507192090799)) (node (lf 1433759) (lf 16040468655) (lf 51133264076821) (lf 3260685)) (node (lf 3246879176145877778440) (lf 3825639449) (lf 6241820701) (lf 3277139)) (node (lf 14966579355) (lf 111063963566275) (lf 131957033337000) (lf 14228185172))) (node (node (node (lf 1613957) (lf 1032246) (lf 1613957) (lf 1613957)) (lf 58827831861283) (lf 14832738501) (lf 141303419314385)) (node (lf 3422724115) (lf 132503030849705) (lf 1777815) (lf 3195163)) (node (lf 10404224882845128286226) (lf 12752216234) (lf 1826911) (lf 3219847)) (node (lf 2886000675) (lf 918844288368394372) (lf 129758144315562) (lf 11275477032))) (node (node (node (lf 7379382255801213173892) (lf 119860995244116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 16040730831) (lf 68726725247036)) (node (lf 29139004497941) (lf 1482805) (lf 14564270233) (lf 3211569)) (node (lf 1946378261) (lf 69823216705591) (lf 51683221176352) (lf 12483338298)) (node (lf 3557138469) (lf 44535120437257) (lf 110016824881924623630434348) (lf 15704662122))) (node (node (node (lf 1679517) (lf 138554169589866) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 101553901283135817486237712) (lf 3187075)) (node (lf 6641530511650192507012) (lf 34638441930791) (lf 122060556427466) (lf 3342661)) (node (lf 1302559) (lf 104465954111648) (lf 7248560196) (lf 1089662)) (node (lf 56628540137507) (lf 58829979623499) (lf 69826572574823) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 128654940913716) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 6241787981) (lf 131407344681134)) (node (lf 1187857) (lf 12819226791) (lf 414379549934518292) (lf 3211535)) (node (lf 88520954929289) (lf 101716973658265) (lf 68725718556701) (lf 3178861)) (node (lf 8191210140627843104918) (lf 5167947843) (lf 59930565173291) (lf 1106022))) (node (node (node (lf 319495) (lf 12483084346) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 1695823) (lf 9445818464107209818288)) (node (lf 5570256915) (lf 16174686381) (lf 1777753) (lf 3277089)) (node (lf 102814874558611) (lf 33539064504365) (lf 8523604047) (lf 1187845)) (node (lf 11208532131) (lf 1630279) (lf 8389501035) (lf 1187894))) (node (node (node (lf 630801) (lf 138552693194836) (lf 630801) (lf 630801)) (lf 7315234859) (lf 14966972615) (lf 17181941980)) (node (lf 83417800140907063963435012) (lf 31339638464533) (lf 52233044189267) (lf 3195197)) (node (lf 4093911069) (lf 69823216672799) (lf 876643) (lf 14228168788)) (node (lf 99517413499043) (lf 396360752573218824) (lf 139104127639757) (lf 16912621692))) (node (node (node (lf 385041) (lf 16912466044) (lf 385041) (lf 385041)) (lf 3288719399) (lf 941365585509941392) (lf 3252619)) (node (lf 30238247673875) (lf 279253966913945638) (lf 122060489179290) (lf 3342663)) (node (lf 2080595991) (lf 140749837828256) (lf 7248314404) (lf 10201653272)) (node (lf 88859811120685952352403462) (lf 12175328513094859710530) (lf 69826572574767) (lf 11274731560))))) (node (node (node (node (node (lf 548871) (lf 11275124776) (lf 548871) (lf 548871)) (lf 1384489) (lf 129207314784459) (lf 69826438324271)) (node (lf 9961593105864873607174) (lf 7449468971) (lf 6107586627) (lf 3178761)) (node (lf 10671562903) (lf 1515577) (lf 6241869853) (lf 3342667)) (node (lf 6375858207) (lf 6644342851) (lf 60480052543526) (lf 442375))) (node (node (node (lf 73733) (lf 13422362678) (lf 73733) (lf 73733)) (lf 8560081976655523119240) (lf 14027432139) (lf 62129789829168)) (node (lf 1187977) (lf 62125695672361) (lf 120960776315076) (lf 3195157)) (node (lf 7969822186296669536392) (lf 34638576115755) (lf 139103053766861) (lf 3162479)) (node (lf 10625473221738958618640) (lf 5704884293) (lf 486447590205374506) (lf 16912449543))) (node (node (node (lf 1630343) (lf 116561655005256) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 6375989323) (lf 6577340466)) (node (lf 84672462880915) (lf 3557187619) (lf 5973385241) (lf 3211559)) (node (lf 120409073901723) (lf 68723570810925) (lf 14967070879) (lf 11274616837)) (node (lf 24741763391523) (lf 13490512067) (lf 8389533805) (lf 14227767313))) (node (node (node (lf 9887797121271134814212) (lf 138553095848026) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234853) (lf 5436465229) (lf 8523726942)) (node (lf 99516339626131) (lf 270245118056103956) (lf 423388948615217178) (lf 3277119)) (node (lf 10805813403) (lf 105015844126878) (lf 6913024035) (lf 15704342533)) (node (lf 1368103) (lf 8560262142083443769540) (lf 9298240007368015970476) (lf 10200989720)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275321384) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2066251531580122365960) (lf 129207314768067) (lf 110621361578709332567638062)) (node (lf 1302663) (lf 4058562945784431853606) (lf 51132995625029) (lf 3178765)) (node (lf 18143619768341) (lf 3825655833) (lf 68725718605853) (lf 3162451)) (node (lf 14966595743) (lf 13356277955) (lf 16108036296) (lf 13422362631))) (node (node (node (lf 1122437) (lf 15704342582) (lf 1122437) (lf 1122437)) (lf 1400875) (lf 14027432133) (lf 132507192074417)) (node (lf 1204243) (lf 97318524526761) (lf 120960574849172) (lf 3211543)) (node (lf 50031738724379) (lf 270248416591036442) (lf 995415378645057692) (lf 3342703)) (node (lf 1335331) (lf 117111747289283) (lf 130857723322570) (lf 10200743953))) (node (node (node (lf 79791760605864921497911300) (lf 131954818023496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 7449862223) (lf 8389492796)) (node (lf 29139004465171) (lf 3691405331) (lf 5973286937) (lf 3195179)) (node (lf 981886983952629915) (lf 1564735) (lf 6241787937) (lf 442373)) (node (lf 29140078370853) (lf 1646665) (lf 68727060930605) (lf 835601))) (node (node (node (lf 1286277) (lf 16912449638) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 62127843418185) (lf 17249050865)) (node (lf 117108525703317) (lf 101167217803412) (lf 122610379350171) (lf 3195205)) (node (lf 14832378013) (lf 17248542881) (lf 7315677221) (lf 16912449541)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 69826572574827) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 252227970163572744) (lf 5167996997) (lf 131957436268750)) (node (lf 1695903) (lf 11745452199) (lf 414379549934633028) (lf 3293453)) (node (lf 3246879176145877762056) (lf 3825541145) (lf 8389369933) (lf 3342675)) (node (lf 12819095703) (lf 1613893) (lf 1925227) (lf 14630469639))) (node (node (node (lf 1105927) (lf 109963645616186) (lf 1105927) (lf 1105927)) (lf 10994520702001000833058) (lf 15906480325) (lf 141303419314353)) (node (lf 5570207763) (lf 16174686383) (lf 1827015) (lf 3277083)) (node (lf 10404368998033204142098) (lf 12752216218) (lf 6376087631) (lf 1105925)) (node (lf 3422871587) (lf 954873085387358340) (lf 130857655943338) (lf 12080021521))) (node (node (node (lf 7379454313395251101828) (lf 14227914836) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703019) (lf 13893198023) (lf 141304224653533)) (node (lf 46731190542357) (lf 33538661834789) (lf 119311307448473) (lf 3244337)) (node (lf 4093878299) (lf 69823216705583) (lf 51682952740896) (lf 13422362629)) (node (lf 88253503491431971867082756) (lf 396360752573235268) (lf 139104396091627) (lf 16107044881))) (node (node (node (lf 1679533) (lf 15704506474) (lf 1679533) (lf 1679533)) (lf 1062946280693907620) (lf 114912858317001) (lf 3195139)) (node (lf 7822122132367603810436) (lf 34638307680295) (lf 122060556427418) (lf 3162439)) (node (lf 2214846487) (lf 140750240546992) (lf 7248560164) (lf 1187847)) (node (lf 56628540203047) (lf 58829979639883) (lf 62129856897103) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 131953475846196) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 7315529805) (lf 1974385)) (node (lf 139273) (lf 16040583343) (lf 121510599237829) (lf 3244303)) (node (lf 119307817394327) (lf 12416524441) (lf 105181121517887267174711324) (lf 3195245)) (node (lf 1318945) (lf 5704818755) (lf 61030076801099) (lf 15704342535))) (node (node (node (lf 581639) (lf 128655343566906) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 5436465227) (lf 9445818463007429755056)) (node (lf 3025491222364862709779) (lf 16174686377) (lf 5973385289) (lf 3178789)) (node (lf 120407060603027) (lf 33539064504349) (lf 8523603999) (lf 1089553)) (node (lf 11476967587) (lf 56629748359235) (lf 7315742797) (lf 12482723857))) (node (node (node (lf 368645) (lf 14228111444) (lf 368645) (lf 368645)) (lf 3288703013) (lf 16040714439) (lf 140754468831452)) (node (lf 83418980732527781374738436) (lf 33538661720085) (lf 51133398278219) (lf 3244349)) (node (lf 6241394717) (lf 11732412989545260630046) (lf 811075) (lf 14630469637)) (node (lf 99517413531813) (lf 128106595147973) (lf 139104127639725) (lf 1032209))) (node (node (lf 647185) (lf 4228259887) (lf 1080978823360118928) (lf 3260675)) (node (lf 30238650343447) (lf 279253966913945622) (lf 1810525) (lf 3162443)) (node (lf 4228112411) (lf 1597507) (lf 61029808365607) (lf 11274616839)) (node (lf 96218610196643) (lf 120410416455883) (lf 69826438324327) (lf 102265856147496))))) (node (node (node (node (node (lf 286739) (lf 128654135607336) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 120410416439491) (lf 69826438291535)) (node (lf 1302673) (lf 4228243495) (lf 6107586579) (lf 3211529)) (node (lf 10671546515) (lf 31339772813337) (lf 51133398294605) (lf 3178833)) (node (lf 10805829787) (lf 5033746499) (lf 56631426072614) (lf 1105974))) (node (node (node (lf 172037) (lf 14227767350) (lf 172037) (lf 172037)) (lf 8560118005452542083208) (lf 13758980293) (lf 62129789599792)) (node (lf 1319057) (lf 11215841098488869093392) (lf 990910679573102740) (lf 3227925)) (node (lf 7969822190145161576584) (lf 34638576115739) (lf 139103053766813) (lf 3211631)) (node (lf 10805829785) (lf 97926090784102505085681668) (lf 495454789460115498) (lf 16912539772))) (node (node (node (lf 40134926082057) (lf 119860189937736) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 7449731147) (lf 2072701)) (node (lf 1220629) (lf 3557187603) (lf 729161) (lf 3227943)) (node (lf 120409073868947) (lf 68723570810909) (lf 122610177917086) (lf 11275378728)) (node (lf 29139809902627) (lf 13893181639) (lf 7584194637) (lf 14228267092))) (node (node (node (lf 1286289) (lf 14630764634) (lf 1286289) (lf 1286289)) (lf 7315365933) (lf 5436465225) (lf 8523726910)) (node (lf 117108525670547) (lf 270246767524872212) (lf 414381199000682522) (lf 3309887)) (node (lf 10537361557) (lf 12819308721) (lf 7181459523) (lf 15704563818)) (node (lf 25841275035683) (lf 7969930299079227113608) (lf 1135039063399170220) (lf 102264782405656)))) (node (node (node (node (lf 1204357) (lf 12080037940) (lf 1204357) (lf 1204357)) (lf 252227970163589156) (lf 981897982156300482) (lf 110621361574202983892762670)) (node (lf 1433735) (lf 11879702699) (lf 51132995624981) (lf 3195149)) (node (lf 18143619751945) (lf 31339638497305) (lf 6241820749) (lf 3195219)) (node (lf 10671579287) (lf 13624713411) (lf 16108036264) (lf 13422878792))) (node (node (node (lf 1220741) (lf 16107044918) (lf 1220741) (lf 1220741)) (lf 58827831877675) (lf 14832771277) (lf 141303419347177)) (node (lf 1543675923) (lf 11879702701) (lf 1827033) (lf 3227927)) (node (lf 50031738740763) (lf 279255615845777434) (lf 1135028616763637916) (lf 3252619)) (node (lf 2617548835) (lf 117111747322053) (lf 130857723322538) (lf 10201735192))) (node (node (node (lf 110512261243017) (lf 138551887888456) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 14027448523) (lf 8389361724)) (node (lf 46731190509587) (lf 3959840803) (lf 14564368585) (lf 3309867)) (node (lf 1286173) (lf 34638576148527) (lf 51683221241936) (lf 1089590)) (node (lf 3020234789) (lf 44535120453701) (lf 8389501005) (lf 1187942))) (node (node (node (lf 1417349) (lf 1032294) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 7583965261) (lf 17249042672)) (node (lf 117110136316053) (lf 12148048020) (lf 121510733373595) (lf 3227973)) (node (lf 14832345237) (lf 17248493745) (lf 6644342821) (lf 16912523388)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 62129856929871) (lf 10201382936)))) (node (node (node (node (lf 1335431) (lf 119858847760436) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 7315497035) (lf 131957436268718)) (node (lf 1695919) (lf 12819226795) (lf 414379549934632980) (lf 3326221)) (node (lf 88520954929301) (lf 12416622761) (lf 8389369885) (lf 3178845)) (node (lf 14966579351) (lf 4899512387) (lf 61030211084363) (lf 14630838362))) (node (node (node (lf 73735) (lf 116560715481146) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 15906611405) (lf 9445818464107210014896)) (node (lf 1812127763) (lf 11879686313) (lf 14966907031) (lf 3178785)) (node (lf 102815008792731) (lf 104466155389082) (lf 8523604059) (lf 1089543)) (node (lf 6644129827) (lf 954875284410613892) (lf 1941613) (lf 12080783412))) (node (node (node (lf 237585) (lf 128657088397396) (lf 237585) (lf 237585)) (lf 3020251173) (lf 14966972619) (lf 140754468831452)) (node (lf 46732801155093) (lf 33538661834773) (lf 119311240331416) (lf 3309873)) (node (lf 6241361947) (lf 69823216705567) (lf 50583441113120) (lf 13422862408)) (node (lf 95119098552483) (lf 396356904081195016) (lf 132507057873101) (lf 16107315312))) (node (node (node (lf 918828892453732484) (lf 138554572243056) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 132505178595529) (lf 3219847)) (node (lf 7822230220957683957892) (lf 30239992635415) (lf 999920078253801626) (lf 3211591)) (node (lf 4228128799) (lf 140750240546976) (lf 6577225764) (lf 1105937)) (node (lf 88858040197222780681601030) (lf 58829979607107) (lf 62129856897071) (lf 10201579544)))) (node (node (node (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603)) (lf 128104447385737) (lf 6241755205) (lf 62129856946257)) (node (lf 270353) (lf 8781505959783715651750) (lf 121510599237781) (lf 3260687)) (node (lf 88520954912905) (lf 1531963) (lf 121510733455565) (lf 3244397)) (node (lf 2214846493) (lf 46734412161093) (lf 61030076801067) (lf 15704580202))) (node (node (node (lf 1122439) (lf 131953878499386) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 5436465223) (lf 811091)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 729173) (lf 3195173)) (node (lf 120409073885339) (lf 68723570860085) (lf 69825364451407) (lf 1187973)) (node (lf 11476983971) (lf 56630151028807) (lf 7315742765) (lf 12483436602))) (node (node (node (lf 368669) (lf 14630568026) (lf 368669) (lf 368669)) (lf 4094042157) (lf 16040845519) (lf 16980476124)) (node (lf 86321931657363) (lf 270246767524986916) (lf 51133398278171) (lf 3277117)) (node (lf 4093878293) (lf 11732696719070832476190) (lf 811043) (lf 14630821978)) (node (lf 774711505958748292) (lf 128106595147913) (lf 139104396091597) (lf 1187966))) (node (node (lf 647175) (lf 7449485359) (lf 6107603027) (lf 3318163)) (node (lf 10256524826167014998022) (lf 252231819058266134) (lf 6241869909) (lf 3195211)) (node (lf 6375596059) (lf 4765294659) (lf 56631493189671) (lf 11275395112)) (node (lf 92370185240710) (lf 129206509478091) (lf 61030076833871) (lf 109962437656616))))) (node (node (node (node (node (lf 548883) (lf 131952670539816) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 129206509461699) (lf 69826438291503)) (node (lf 1433745) (lf 7449468967) (lf 12470404363979179180050) (lf 3227913)) (node (lf 711652314142883974) (lf 3825655861) (lf 68725718605909) (lf 3211601)) (node (lf 10805829783) (lf 5570617411) (lf 60480052314150) (lf 12482723847))) (node (node (node (lf 303109) (lf 14630469686) (lf 303109) (lf 303109)) (lf 8560118009301034123400) (lf 14832738507) (lf 62129655382064)) (node (lf 1450129) (lf 11216124826914795126800) (lf 120960776315028) (lf 3277077)) (node (lf 7969822190145161560200) (lf 279256166205636650) (lf 139103053717709) (lf 3285391)) (node (lf 10805813401) (lf 112713432342723) (lf 130307900137643) (lf 1032199))) (node (node (node (lf 79790579942186610048679940) (lf 13422608456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167055019) (lf 6375989319) (lf 68726792364093)) (node (lf 29138736029715) (lf 3959873587) (lf 5973286937) (lf 3309863)) (node (lf 837756402579759250) (lf 11658617006051033448476) (lf 6376104025) (lf 12080021509)) (node (lf 2751766563) (lf 13893165251) (lf 7584194605) (lf 14630469649))) (node (node (node (lf 1417361) (lf 15704342630) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 7583965263) (lf 8523595838)) (node (lf 117110136283283) (lf 12349513892) (lf 423388398255423514) (lf 3350935)) (node (lf 14832345243) (lf 17248542905) (lf 7181459491) (lf 16107044869)) (node (lf 30239321546787) (lf 8560226109437932765320) (lf 1957999) (lf 109961363914776)))) (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (lf 252224121671548936) (lf 1053955576194228418) (lf 132507192090831)) (node (lf 1695879) (lf 12819243183) (lf 46734814781461) (lf 3244301)) (node (lf 3246879172297385738248) (lf 3825639465) (lf 8389369941) (lf 3227987)) (node (lf 12819095707) (lf 13624729795) (lf 15638003880) (lf 14227767303))) (node (node (node (lf 1351813) (lf 16912449590) (lf 1351813) (lf 1351813)) (lf 58827831894059) (lf 15906513101) (lf 141303419347153)) (node (lf 1812111379) (lf 11879702697) (lf 1777863) (lf 3162395)) (node (lf 50031738707987) (lf 105015911211163) (lf 1135028616360984732) (lf 3187075)) (node (lf 2885984291) (lf 7822338331541218279556) (lf 1071986469458493610) (lf 11274616849))) (node (node (node (lf 6198790635083801870468) (lf 13422805064) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944578930204834) (lf 14966989007) (lf 68726725247036)) (node (lf 46732801122323) (lf 3959840787) (lf 14564368537) (lf 3178801)) (node (lf 2214830107) (lf 34638576148511) (lf 51683221241888) (lf 12482723845)) (node (lf 3557105701) (lf 44535120453641) (lf 8389500973) (lf 15704342545))) (node (node (node (lf 1417373) (lf 131957099724906) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 7583965257) (lf 3162371)) (node (lf 117110136348821) (lf 101167217803412) (lf 122610245001371) (lf 3293509)) (node (lf 990879889489084564) (lf 17248428193) (lf 7315431461) (lf 1032197)) (node (lf 56628003266595) (lf 1663051) (lf 62129856929839) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 12080431156) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 5436448837) (lf 131957436039342)) (node (lf 927837191354318982) (lf 16040452267) (lf 396363501956268052) (lf 3162383)) (node (lf 84122774184073) (lf 12416622745) (lf 68725718556749) (lf 3318163)) (node (lf 14966841503) (lf 46734412128323) (lf 59930565173323) (lf 835591))) (node (node (node (lf 188423) (lf 119859250413626) (lf 188423) (lf 188423)) (lf 10994736881380318609451) (lf 8707854109071898132676) (lf 8892402629997261095088)) (node (lf 5570224147) (lf 132503030833321) (lf 122060287819926) (lf 3211553)) (node (lf 120407194837147) (lf 12550750362) (lf 6376087583) (lf 1106053)) (node (lf 3615787041520735256611) (lf 954875284611965060) (lf 7584194667) (lf 442385))) (node (node (node (lf 368657) (lf 131955623329876) (lf 368657) (lf 368657)) (lf 4094009387) (lf 16040714443) (lf 17181941996)) (node (lf 46732801187861) (lf 29140480991253) (lf 1794139) (lf 3178813)) (node (lf 2214830101) (lf 69823216672815) (lf 843875) (lf 14227767301)) (node (lf 99517145063587) (lf 396360752573235208) (lf 132507057873069) (lf 16912449553))) (node (node (node (lf 253969) (lf 16107159664) (lf 253969) (lf 253969)) (lf 3288719403) (lf 132505178579145) (lf 3227907)) (node (lf 1237015) (lf 34638307581975) (lf 120960977551514) (lf 3227975)) (node (lf 6375612447) (lf 140750240481440) (lf 59380205125668) (lf 1187975)) (node (lf 88859811084653856798556166) (lf 12175256455500821782594) (lf 69826572574799) (lf 98967321215016)))) (node (node (node (node (lf 873787397950718084) (lf 12080627764) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 7315497029) (lf 62129856946225)) (node (lf 401425) (lf 1450033) (lf 119311307415701) (lf 3293455)) (node (lf 6789122479188201341064) (lf 34638710399003) (lf 139103053766869) (lf 3309933)) (node (lf 2214846489) (lf 5167980613) (lf 495455339820105802) (lf 16107044871))) (node (node (node (lf 1237127) (lf 138550948364346) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 6376005711) (lf 811059)) (node (lf 10403094675) (lf 3691421747) (lf 5973385241) (lf 3227941)) (node (lf 102815008776339) (lf 68723570860077) (lf 69825364451359) (lf 10200743941)) (node (lf 93469629776035) (lf 12027628456416746422278) (lf 68726792478797) (lf 13422362641))) (node (node (node (lf 630813) (lf 128657491050586) (lf 630813) (lf 630813)) (lf 7315267629) (lf 8781650092566125297862) (lf 140754468831452)) (node (lf 99516071190675) (lf 270246767524986900) (lf 423388948615282762) (lf 3309885)) (node (lf 6241361941) (lf 12819325103) (lf 7181492323) (lf 835589)) (node (lf 810740302977712260) (lf 128107132035269) (lf 139104396091565) (lf 92369177608216))) (node (node (lf 385055) (lf 3154468903) (lf 5704933443) (lf 3326211)) (node (lf 10256632915856606773254) (lf 279253966913847318) (lf 6241869901) (lf 3260747)) (node (lf 4228112407) (lf 5033730115) (lf 61029808136231) (lf 12080021511)) (node (lf 95668787273862) (lf 120410282221763) (lf 61030076833839) (lf 116559507521576))))))
set_option maxRecDepth 524288 in
private def p2420996 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x271a4e4c46f07a5271e29a86628d371a6c04149c5864a166c32145678ace190a4e1c5fb0cc527061a88666937f13ec32449bd81ee0bea4ddc4fb134926e62e18570936f07042b949b58f5a03b418b81269367155c3e649ab93561f7429889ae936319242f385b50c7126be05380a512b6199a4d5c089010a151427587b90fba14c44d583670cce0d444d6c3330f7926ae3ee8531014e029433389a986960dc24d3c0a501460c0c183830b0f6a1eb426780ed024d26962e18648934711bc262854c93430afc16e499f8b6a195a4cec3b912f5266606289989337039c1764999872612a24cbc1cf118526560e78574932716d42b849918f9a263e2f88662931b0354170498b8aae26260f68582930f12ec237854c928b130c4a2498580d201942974983857e190a4c0c58503da1ec24bfc3b907c9254e2ac895292fb0e84249497b8bce16024bcc5eb0cc525de2ac85b70ae525d60cf855292e711f44b8c4fd092925be23e849492db15642b9496b8bf6160246fc3a111bd25a6237862092bb11bc313495b86960dda494c5fb0b0522c61cf85708d8b14c42784679859e190a337c6790f62073c3da88b1062e22c433c87b1038e07340e781c10fa2256c3e2866f0fb219c62dc894a8cdf070433c87b1039e07340e388b112b61f143d687d10972022403480650e7a257406280f3003602ac05f840f113a1dcc39c80990d8a0e6c005866f0ce21a2c03185110342125423e87c9125213e2362c5590ae21b142da84fb0cb9257633c87b1039e1ed40e082ec92b71eb43d887b5097213343e080450fa21564176849f093a25743ec895b0d8215c43ea85b50cd6197a4adc39f072a256a4aec5590b7219242b8841d072a25724b3c393095525962b889638b6a19724b0c5b90c95257e0f6858492b70c0c3b98739013212ac062811312b60684447495b8606256c087495d86061dcc39c80990c9213ec28a84ab00c60314345810f0ce219bc005895b81f21ee2327c50f0c9d255e23f8481111d22c633c87b1039e1ed4451c1c105cd22762ac85bb074615c2362c5590ae2126424985bb08fe1dcc39c80990192034c44746798cf21f32360c559116119ce39886728ceb19d41cd88a28cfb227404146798fa2156433c87d50b6e17a410181c109721dcc39c80a7014602642b885830b02188431181e3035a0df420b83cd087a096c10f86c506061ed40e983190d761af436087ad0f7219c433a867d12aa19bc34286ef0016012c1d280c9021d1b163b98739014e028c04c85830b0218840f1837d082e0f3421e821f06061b1433a86730d1a1bac0058063074a0b14066848105be058424a46c58ee61bd41df467983821f442ac89570f6a07240e887dd0bf6080c3b98739014e028c04c85830b02078c11185890f820eec1de86630cca0a140c180830d321a6c33a86790ce61b2c37e86c5001607d416283510c8608cc24285a58b4a168420a83f692af1f4418a8559014e028c4ab495981a20b7a4abc21f03c6160c2fd87dc92ab1dcc39c809901f203ec44149538b6e25024a8c3310f79253e3458062929b0cf4326494b8a1e19224a4c66506960cc244ac6711129251e2dc8648928b035424a494381aa0b7a4a0c3a10ae124fe04186090d3e1c5c39446fb8e5e1bea49ec38d084a0ed249dc66b0cb2195c29485dc875f10c41d7493988620ed249bc6570bbe227c32c4935808a044a499c18703260dda44fc525113d24160b58435120924c615d837291e30c1c478492f83f60892496c5e70cc924ae2dc8762925314c42a746e381060d6c34e87270dc51b6639886d8920f10fc48348e9862a23a248ec029004a2472493c3150d430aec1b8468181061a043504925867a0ca2491c46f0aa524860a284f8923f190424b491d8a1e126248dc6050cc524661858112922f14e433445dd8bba241248ac5f11227155c2c049118aae1612487c6070cc9243614c809692170ee42c049098a72154c483c4410cc524162ef807492070b1c17c46af8e5e1aba480c5310ccd23fe333844b0cc923f604181330d321ac639886b091f70d2c33348f98abe160a47bc541081213e247ac3ab094523ce2988662919300a401288c891e3009c01288ef857e0b82476c5350ccd23ae471874691d30aec1bc48e78576089a472c2c111c7009c01282e091c317c433248df88de0f6246ec8d70ebd236e280864c91b30ef42c048d78052009c46ac5570ae9234e39686c491a3009c0118212919f1a6c37bc72d0ded23362af8642919717ec33248c988fa125a463c2c1067a0b72462c3a10ae9230e2ab85728b9317242e58062918311f4321427784ee08ca45fc6fb0e5e1ba245ec5590b6e168245dc5590b72167a45cc13d028a050c45c801f047a090c03a83fb012d22e609e814307fe101403a8239012d22de2058249003d22d62ac85a4916710a41358074916316dc2b848af818a1252456c333032e13ca455c14509e522a61b08332914f07b417c48a5886a16aa451c673001522860678494911b002c0e8888c913f148c03a489d8d32226e03188998cea1a3244bc5e90b052256337800a9127102c2d8489181ae223e005888d80c619bc397868a9113222434b488b8df622263978704910f176c2ec8074910b0d44332488383e207cc440c00b010619cc398869890ff1a64041487d871a16aa43dc0ed0951) (q (ReplayFast.packedGroup 6 0x1cc4346819510260afc1838a39146e22e4326834300c6106c1b8819b0aa922e6289864700c6098c16e4195857620943c887c5124e06541998331052e061445c85b9012e183c42a4a19904a289c42b885b0cd621640c38843098a0aec2f381951026286451ec4c514720afc1838a3514661f0c3ab878f1212020c34c87310d1a28dc51dc5cd0b9e018a51cc515068a193251bc64b0c920d141a1851300c528d6144828705f128ce1ac8a018a76199a0cac2bb104a1e443e28759124e066c48488b90b6a16e442a8331032a09041248247034a025c50085aa91731e443e1878f0f8a1d6432484fb0a261404428819506660cc40d288b9028a08ac27885310a82199c04b835706b2091c121808310aa007c34c855906f61cc42d186fd07ed289e42d8187144e210a518c0d1068a0b7a513c61b0cda11bc5158a270c4128b60af82de945717c4429469380c61c5c3494a218c7a15c2508c50110a10db629a8978830f214c0c3831b06da288442b82bb0f8a2842510ca2b040620941e58187062a204c1b6885b0aae24544fc8a2103e615c41be8a2c945f0e1c2c04a2b904a061c18a881306da216c15f88530bce0f2c3e187570bf617c442a88570576162431a85b50ba621642ab8a2b0c8519ce339800a942328441bb4a2d8f861d5c51088c30ae207443118621054a105c36a83a50ddf1c5c37748cf818e02ea1b6c187104a0c5440982bf07961f0c3c7885310b6155c1b6858303e6198c29d85390106233c517436d90b6214c0c38825062a204c1b682bf0be2215c2c4866b145a216244cc2a500c622643684a2f8aae16043218387077d28b62f383cb0f221f0c3ab878f0f8a1d642ab86050c0e17ec3218855145616d42e685cf0c6e11dc23a8331048e090404b807502e2053433e4a2b8c9619242b883450686144c1c08a2980c60e9434786ed8e5a1bb2513c9c710a21e443e287590b6e2154198824111e6227c27888b909e5289613d827905f1288e12383308dd71cc43754a218b6a170c50fc65710b1287605f816501e9286e0dd81e09433066c1b84187830e214a50bc1f10ac6160a508ca0b06651b4e1578372830f061c42d86d310ae0aec5084a138a6a270a444c4711112020a369c7c50eb217c4508829f056a188c2da85c30da62162508c7c503291b4e32e889f138e2142350c249066106561998a0b06e1061e0c384d1009a04940d281950d42216450989ae832b1344026812506de06542c482270452078c0e085570b0a0ee450c419589a20134092836f104a1f0c3ab885710b617c42ab83cb040628442e285c713f224540f181f30772087c0e0857507260df41d283e50dda118439686250da60a920c3c791032a285c0c3837493b30a7c1b949af9262215a350c04d09a21e443e2875906e60dd415782b5034e025c03a83c508e60f941d389390866196a0cac791142e065442b86a1030f061c4ec419590b6186c2f88195143621620cac7910f8a1d644d78107031a06540c3866306e214d415a8851113e13ca50dc6450cd9285e2ab87910eb213440268101142e215c15d85890452089c0e081b9003e0f0c50cc3e9072615d250bc101009a040c42d87c50eb2284c42c8331066628542da85b70cba21540b38241113e052250ac5f11421284e42d85f10b8628462ab85730c46160c0e0829f03c6087a507c501134928361dc8914941706140b181a8941308ac45e4a078a021922502c4070721280e23b863694030ff42038075003e04e419949ff8106275434149fd854a020c4ea86ce93f71b3c379c72f0de527e62ab85f10b0527de1638351065127d6038806f0bc127ce28a864d02b2153a4f8c5290a4e01d24f7c55712812436020890c93db12ec23e897c93d70b0415f882093af155c2ac886693ab1cbc34b49bd871a103a4d5c02d006212aa391c72f0e45269e16082dc930b155c4ca48b793aa1f743ec89850faa13ec45b895b8152029c05286490b6a18e42f3895b0cc926461a589bc916f1ee43ee87d9130a1f5427d88b706960d443de86490b6a26443e687b9014e0294051808700ce1cf43bb8333066213b42ab85b90fa216ac12485e70c5208042c181ed0f62249c0f082229303157c2fd8988916f269c07b87b90fb20194034852f0f9a1f744c287d5132226ac05480a70eee022427d86490cca16d42f385fb0c6e1f442d585ad09da102c45b849d096e0ee41e485891366260245bc40b0e7a1ddc06188b7003e1ef40dd894d05da1ed24d3c7cd0f721f743ec899100ca1cf43bb806909f614bc4d386490cca0bfc17d85b50bce17ec0f682bf058e1f443d887b50f7a16ac2d68315116e039c17449d5930a1f5433589d50f9a1f744eb866493d30afc18382fa93bf19ac31c49859322261428f89bb0fb1261630d808701121f144c287b90f9a185c3ee85f113d21f44332899106960d443de89d50ca6277a4f4c5f10ee6026439c855f12f2160c33281830a720bcc321847f0902220a4f3c9a905f5279606a849893c70e8424c49e186360dc24efc5ab09da0cca4eec3a107a5276e1a5866493b3041c4d7c0c1066526463e489af0faa1f7429a899093a7073c17049af8f92274c4d787dc93a719ac4e949d78152029c2f385fb0c72174c3e849af8a6a26ba4eac0a7014a256a4e9c06500d214b24e8c045041d273e4d387b8939b14d44d149cb8be2) (ReplayFast.packedGroup 6 0xce40e582dc8a971a8c281854b113604440e58a7a951b21bc237884895170fe437d894e951325140a74a8786a2229a3e0c35105f51d5642487550f8229ca542c6670cc618042dd85bd06762a0e1aa83530cf92a062ac86428cf7036c33d86a694ff1fbc3d6874114e529f6352868e94f70b0428184ff129e0ce417189a7015a0c3406d4a798ee21f74539887294ef11bc1eb4a75814202742a94a738cb214a450c4a718f92005c00980150e2529be3ad87930f8e20040e7830f14cd29b6160864294bf297c0984a6b8d5a1a6a534c1a30cfe1ae237fc1a307f21bfc35c4a678582190c17089a70ab6157406b80cf067222544a78a658a1a298e1d1849294c3155c321414f88fa13f42a6854f120e1a4435c81a3029e138252fc6b110fd297627e8643092a138426f855b0aba1534057843b1101296e2a789090a1a19f252cca5906120c3c4064a598fee0c1c3fc4a57889e11641f54a5588da119c33e4a5381de0ba2528ca510ff20c4c3f14a5186160c243ef4a4f8b7220aa526c4c50ff9292e1898045042529260c581a8948f092445c85ac948b22e42d54a43812a11542d987750495290622c8455072128fe41d89c1105524a62af89288f531ea451ec5b910e5286e4e0882d12f220aa4afc5e90b3d24e60c881468f531e7443947a593ae16e42b847a18e661e762ac85708f33170c2dc886e8f2b202c43688310f23155c4af478d8c5218b42d54789898a13243f34785875a0f92029c0a300a51e06254816d09451df6016803109491de603881468bcb16ac3ba85e48eef073c46347758b5609ac2d9476d839a230a00fc769003d1d963ac877c8ec31d343bc473d8eda1dda39bc7710ee91cce3b287328e631d54398472f8e921cba396c7410e591c9e3b087268e371d1438d47178ea21c5a389c75d0e25025e39e80968e231cf4388470f8e761c3a01ec02b007900ce39a80328dcf0084373447b805e11ea029c02b00a5013e015804e80a300ac028404981360122023c09b008d012e04d804a809300d40244047806a011a025c0350095025e39b8096802f005c04b4015802a025a009c013012d007e3d0801e8efb1e4400f47798f0a007a3bbc7a5003d1dd63d4801e8e671e7400f47318f1a007a397c781003d1cb63bc801e8e4f1e6400f471b8efa007a38bc789003d1c4e3ca801e8e231ddc00f470f8eea007a046c08d003d022e045801e8087010c00f40418082007a01ec03d003d00ce019801e8dcf1ccc00f408f811e007a01fc03f003d018e373806280171b9c00546898dce1a22041c71701051c0638b87008d231c9c348467f8e4e19fa33dc7270cf51bfe39386fe8d2b1cb434a46778e5a19da35fc72d0d7d1ab639686ac8d4b1cb435246878e5a1a1a385c7310e151c36398871a8dfb1cc437e46cb8e621b2a35ec7310d791a8e39886a28d3f1cbc34f46c98e5e1b22354c72f0d51121e38884868e171c34243469f8e16121a34ec713090d1a56387848681071a7c04146918d3a020a031c69500c51a3e34780628cff1a44031400b8cfe002a33dc67b001519de33b800a9183156446048838072220a482c0a5120924de335893681fb00dc07e42a7813e0a9a154c09f0551068e04e81a281b7009406d42a5813e0a920e9c02703a503fe01b80fe83ef00e40fb41f5807207d20fcc03903f10efe01d83be878300ec1e043a580520e92024c0230091011e011804688e30284238404b8046012a06cc02501b111ee1348a1a875f00c41d74479806224e21e4c04307910ece01883b280a700f402940a9815211e215ec0a908f503c601680f081e700b407940f5805a03d213bc0a70579013e01e804e80a300f4028425384a609da0d4c0a50351041e01f810683ff01040ff41fd808207f2100c04104010ed601883b4876300c41d843b780620eda0f0c02f03c1077601781dc83bf00bc0ef4a0b814a282a50ec02d143926f621289bc927b00c449e4187830e214a4d7c04d0249061e4d78186947717ac3324a37881213c2518c4090b6128ae23983e4944f174c32b4a1f834e0de231dc63508a218ea4d7c85b0f221f141af8361012e0d2c33286670bce17ec29a885510a2102447b832f0b651a6629d89fc8d1b0d5c332468b809a049a2e4c5a709ed170651c860101061a64398868d146e17042df8062832b06441994187832a1f143ac85c910ae0aec50f8187108626bc18d87e9062a204c41283030d16216a50fc85906ee241632b89050cb122e62ea85d700e917260c38843135e0c6c18a8813104a0c0c0ca82031172172250cc8870cad27661208330935f06544ec89ae93ab275404149d9830e210c0ca846f1172276431248b99456216a34bc26b0499172615f87e90f861d5c23786210c4a16d412f8a25054a1b44398868d143e28c42e44195904a061c4218a2710ae19ac42d8859032a0c0c18d83150fd2204c345c68b147228cc3e187570f1e22e4332866306ae14e434b48b9857e13145198a3d117214e422084490a9a0f5c323810d05bd22e615f8a3514721f0c3ab878f0d2f020c34c87310d1a28ea345ca330f861d5c3c78a370d161cbc34b88b90cca198c1ab8539010522e63ab87c3146e1a2c3978697057e28cc3c78a35010618144294195904a289c42b885b0cd621640c38843098a28cc15d87c30eae1e3c50c86650cc60d5c29c80830d32))) (q (q (ReplayFast.packedGroup 6 0xd4c43f4ae18b9e1db23e0c2c70f81000e0018ad995b2207a56fc66706a60d5432686490a9a079419f841b0cf92b7619f8adb8b9e192a56cc7f7101a29641638351114e205a054c42301511ed63da8013002e00543974ad583ca275455986b508362a62569c87f0b9a226a508c50f14212b3e42985f110ad000e0018acf101505e60bc80b50265000e0018ad3159a296456a4ad7802a1c6a56ac6670a7214ec51c877b0e861ebc3a2c33d129a192c28982c1134e0c9c33282630e8923c6478874a94fb29f406d4ad3959e2b42548c51315212b461a887f89567226c559887e959f000c566c30f0eed2b2e2328552956714e40f289070a2629a42a945998b3208d218fc35306aa0c7c44d887f0a722aca564c6b302652b1e18f889a958b0014004848695671adc43f89070346154a52ec59d04690c96287894c83cb14e4559400380060c9440f881d03ca29744094ac394aa1532560c81b0be2205a33ac8190bd6206a066c4bd13aa21fc5378abf092a124c1d1839b129e033433941e59582207433287b50e9219d430181e5103119d6333853b0ce92b0640e835506a619d255dc4bd13aa21fc5378abb157e125255dc0d30192253c1cb86728ceb1ed43a487b30efe135c32b893703ca16d440d88190ab217ac360889d0b3e25e41cd844307ee1bf443f42cd891e190c2ba82cd0ce9123e2ae855b0ce50c960018325091e2aec43c4abf88fe12043394abb90120c3c40484d70fae1e8c0e7820b156b0d44417448f864a000c247880b0fb61e9c3b7830f156d123e52c848e94b70e8424b448f891e073c55d48e3897a2ad40d18a5a84170b0425e82e101aa033c18f8aab11c61994333853b0a72267c2bb89d510fe1a0c35a86cf129e1ac453781a302661554196846908da06c402482a704152aee16088e315722adc01a8039041d2ae604d809f0425299e1d084930c7a23124cfc27d050e08323a2c2830cf915de25e8ab887070e0c321448f85821ebc3a1877b097a1d141708a670c7a123c4cf85768e8b1dec3a187af03a207243a28aba957b275443f894f14de0e8c24c4abb897a2aac33186650a7614e41a98ab993aa1a6c43f894f14de0e5c4508676956f12f416081cf029e299a450c48111410e5e23f8397092529ae17d8a3514d603f255ac6b50d6e27545378ab3920e1532558c3a10af12abe311862105422952556c23f0b591d163a287b1126e201c2f581e510092aae160833b01ae0b7a192c003064a2a8c43c4aa9802e004c0204aa3954e2a8a385c70b0c852a9e29c853b10120c3c37f876b0fae1e8c54f833b154e29fc4354aa7910a20ba552c04507b12a8e4e0882e864b29741924aa18b8a11b43104a7f839e155c4cb860714fd0c9619287fe953f073c4d34a7b839e15e252ec51f0cb123f614188fc864b1d643e281cf126e215c4bb885503cb19642928a18825b11544de400383ca000c40f88130e8e1dfc3d98815097a13f423e853509c2199c0968353064a29722cdc5610ac622022a5c5eb1109000e0f280030ede1e9c3ed880b10b6219423e830f097a073c533400383ca152c00185350b362142537c5110a1a226a37fc30f063f0b0453d40038a960c7c25e80030b370c3c25e82c1039e29bc0a7c2e100fb18f424785748007199c1a9835514ea198c160847d09fa1f240a7864309be124c24a854f000601f42cd841301ae1bfa18fc54b10a22164333830f039e269c18f86590cae13ec2da84e10c7a15ca542c5f111091f2627e847d12891d7623f848111291d562868a90898f11bc263854c8a970b043ff88010a6a199c1a98355097a11f43bd87430f5e29720f2c1e50a961d243da881d102a1d5453988188eab14d43da874912f224ec40d469f953a190c2cac4850ced152e0f285950d3e152c29a875d0f92218c539885e8a97073c18782c105ba199c4e0834b06aa0d4c18f875510c6152c53c4a7f8aea21fc20f889a8a971f5c3d1830f11ca122425c84cf099a1fcc426804514960a7c1bb819b1212154c2a7887f13aa11a42a54a7985c20314253823109f618f42704755839e0c3c1708a790972133c2668a750eaa29fc0228a4b018e083c14f803906ee066c48481110d361ab407f4a7985c203142548393133e15e24ccc5d100c61c8234fc59510121ec43a28a73100916560f28595100214d44e087f88b2b07942ca88630a6a1dac3eb87a3039e15641878573150a269a32fc7cb0f2e19f22ddc2a7042516561608489061e165429a875b0f8e15640e786430ae615d416e82e1016616ec2de838106761a7c4a745958b2a133418782c10ab2073c1184595861e0b0424486670cc60d541a986010b2a1e4c3e388450ab2073c34886430aea0b840598395090d165618782c10ab2073c2b982dd0b6a165418f865f09f6138a0f2c87910ca207c0f285330a6e29e42ac82c11016073c3ed87a70ede0c3c118857305ba133c26685bb0b7a0cec3fa884f129e011452589d504f2083a0f2c81f03ca21e2118c57513320b820f2c2c11016073c3ed87a70ede122418782e105ba29e4062833b0672156454e85730c8615d42da85bb090a0e4c32f868f129e19dc25484fb0d4a1bb411884b90a9a153c06d83a5036e11940cf81e513a92a762b28a9b8906190a54cc1a30aa92a5e0f581e911012a5626784a2952713fc548c4690a992a3e0cd837694f7) (ReplayFast.packedGroup 6 0x73c17080c5041523f616f80c50955239626684a28d4700dc405830f10ee1f6c3d3876f058213240e782e1018a1e4c432853311c6213c2378a4b154a0a841cf86a310fd238e26682310ffb155c43647938a3e082e4b3820a8eef133c2534599839e0b84062817f14f221920bfc51f094d02ee0bf80ba836b06d42cc474581422952385c6f5077d1aa655f86428d470c344ac8ac688331064278403794b200dc351877b0e861ebc568866711fe14ec51c87448d471ddc01b412b8a0604aa105c96314f504ae09584e0806f00dc4e0820b105d10660c884f68783068c34886b8863f154c20c854e841700dc33380030416238a141c4c51045082e33185f101ff270441440cb82ca02fc0784037954e00dc188895911ca14e429d85350a62082c1608003063a03fc3d7877b1002147c06584f3099a04a43fe831f0cca0cb41948257050621fc041865d11361b542da866b08d20a943138806863f1dec3d785390a760d4c33080830daa19ac403811188de1884312825f054903fe01b85350416000c37f80ff0cca044433588610be22172088c31112b22394264853105820c7428f80cb09e604a419683290222027404d811305b62ae2088c283099214e429d85350912133408885eb11fa21fc3658235000a00240da870a82230c7c088866b0f3d044602284c9062214e429d887f0d36020c335889b0dee1b5423482a707ae0f64416821106fa07b41e040ff8dfe0c444ac88e50a7214ec29a848900060d4433080ff02221e4c571866b11362a844304111862225644728531063a1a8c06540ff89920c4404e805901362bac08981110a36031c38a86a901fd1a8e26484cd11c61a8c47ec03b006a29dc3c546a38a3e198429d8963155d0c7e335884a806f082c01b831f154516761a881ed12050c7e25c85350a620c7418f80cb10010c7e187853105820c740658827150e2172065c51f1356128c25384f309e2059405f8147071a10940498085081e221c32e40378a7214ec10582c1000600dc3d187d7101219b4187861b105e0d444428a3514d60bec17c8083016e02d40f687290c860cb42ce8608806f032c27d85350582000c01b88010fd6133c1878564806f13ec160831f061e00dc3d584cf0acb2bb4253431f8a6213cc27889ab063a1ec43ef84cf0946129c1c6842501d603840a3865d0126221c207403785820c3c01b830f0aca239437f853109f613cc09485490a7214ec24482c111fa1994196828310fe1a8c365866b063e17ac11a8005038a036c17048fd95de238e1a887838cd620b22b2c2c11459032e29c853b0a6a0b040018aeb01961e4c400830f15ee209a065caa315d614c428f84f309e204a44d585390a760b0406587b10e861dec52c87df099e1fe425384a3110a28d44fb80eb084a1a4419d833900ea1ae432e85df15ce201a065c2c1061e032c01bc03700720bf43c140cb861e239437f85390a760b04065866506520cb419d82830d221ae4573866b063f20b448181ed10d1032e29c853b06a20d4c3308ae30d221ae436583ef058219ac4168ae70676269c16f832b038a032c11a86730aca258c2cf417d85820b7c1948327019e05f447e420b8006238c105866706aa0d4c18f87af0ef620043ff847d09fa12f4544431f8cce0d4c1aa8663063e0c3457a88590eae1f0c3c78851099219ac37f88570bee2564571889b14aa13fc2a6431f863e2704412431f8cce2bc427e85110a1a1d6c3c987c7061e12f418f420b8a6a14ec29c875b0f261f1c400886310a212f457a86ff15d2082c1a98ae30d2229bc35c866b0346218452a855491c7000c54c8ac311c6202433588070cc617c440148e38cce0d4c1aa866311c60c3457a88590eae1f0c3c786ff0cd6215c2fb895910fe226c210841d14f5238e4e088e3104928b619d8a2c91c71444333835306aa270418784bd0dfe239453a878311c52b0e27d82c10a622b0c3ff84f302521dec3a187af0a7214ec568866515e70cb41948257050629bc43f4aef8cc22b8c310842111352b0e29c853b0a6213ec1608ac310b21f0c3c7830f0dfe13cc094866b10ae20941a88885120628d419685eb03ce21fc36582349587135c56187b7061e0d4448181ed0f952b0e29c82c1061e1bfc4728a6f15e60d443c18ae29533000c54c89c10ff220943db84bd15862bba54cc2c10a7614e454c87af0e861dec3ff87f9097a29641a88885114229ac4818a3501aa251443f82e1035a2afa54cc5390a76135c1608a99061a2bd442c87c30f1e209437f8351110a256417d8903146a19ac07c81e710fe215c35886cb0bd604cc11a832c953314e429d82c115321f0c3c78825061e2bde1a8888514d60bec05689d295332a64050809d097a155254cc4d7058212f45748a9915e7082c01b803906021e0a54cc30f11ca14e429d835106a620bc3c1866b13aa0c7c41686b508da2a62561c66706a60d541868af310b21d5c3e1878f09921bfc335885712b22b0a579c66706a60d5425f8aeb03ca2bca4acc2c10676256257ac0d5061a0b044e94af381aa12fc18682c10dfe239417081c5157600dc01a810e95e312f453a8aef8cce0d4c1aa830f0dfe2ba447288e30a9e15343d181a30cd61adc3cf846d11352bb606289d295d7028404e855484170c3c0e7820a95d30c3c5554ae794aa2a62572c33f0c9609641934ae386aa)) (q (ReplayFast.packedGroup 6 0x1da41c4c66b0cad00c60e78307057e0c7439d802115b60b8416e83450712226c4a7868f0da21abc37681810062035406381310eb218f459285750b860e041d28a4b144a0a9a0c0c35905f6060433343898b9a29ec08dc41d0c9100c618381cf057e0b741a282e1063a1abc08d8031015e04c2018c30715b6008415f82dd068a1cec32485cd0d1e1a94008800f001a16e43998b390b6a0b8439a8031005a12443b280db016602b41c482fb15fe1c4c1a58ad50b560ccc25c84ed0949124625e807d0ad1046e18381cf057e0b741a282e115b61cec39a80210922191c5928a7b0aba156c20e8895015a2bfc559402b80562cd408d4759857e1cd40108643161e156c44a80f9119d1d061a188e289630d6407d82fa823700ac3b8874d02360044007800d0962131426487310e82162458f44b1860e0afc39d8735004219343248a39146607941a185cd167d046e008800f001a025e4d2801e8057080c3a68307057e1aa418e87710022003c006873d00561cb404b87690cd60aec25887590986035432c84fb1286125424c82e114660794130811b0dae1c141a4805f02b2155408983d108e112c6008800f001a1d4432c871309f6132429a86670a9e0d2c5474097801a003c008873d063a025c25887648ea300c40168b328dff14d433384e1069604a419944b1806200b4008800f001a26ac25484fb0a3e1c4c29a84c71681025e2648307057e1cec01080d512860b84130809709621444286806a896328cc13081e502361a0c36b828b03420d22145c555022611bc025411b8e761cd4010875d13aa06b40d78357144a28d4145409781aa130c39d8021128a125c0b0841d00d70d2433f86dc80570c6c04b874d060e0afc016802b005e01ac091811b055e12c411284d10b1512c600782008237003c354874d005600bc10f81e305f20d2c19882930401025e354802b001e00bc15d806d043e0d7c100406d8cd624c2035c31b0d521d3418382bf00da01ac018802b0022003c006802f01ee0bec17e834b03c60ccc198821f031a0a3415d8149049a025c00f8541081213c427d851f0eb212f4258819b02361554230846f0e620f141f244b1805a00ac25881268d531d343a88b450d521d043b88011001e00345a7872f060e1bfc3be4b1f86362c7a37fc3510e761cd40108a010cca23fc37f477d801e00340088b4f0e5e0c1c3b88351058e00b40158765006e0c6c17d80f7099e048a354c011001e003439e86a90efa1d92354cb4f0022003c006872f0ee203541858351058e1cec39a802105c2270433288ff05f60be40d68181146a03e443f848f0d511df63b88031005a0044007800d16422702248c4b90022003c00684fb09221df43b24b458ea20044007800d169e2d143974b5786fe0fda5aac2c705f92d4e28789a496a319fc36e8346969f00b401782ec94030d545004b4d8622250a48bc5f7122d2d2e5378b4981ae12525a3c5f70a72198a5a2cb3512992d0e19e864a96332c642794b41899a1cc259fc89b167b21fc59dc357146a199259cc73b0022003c010800d0bce1994331872706ae2c344894b37848e16b259ac011001e003427d850f13561d92599c51f09552cc634f83f6965f15a43244b2d8ada125a2b4c6430ad2124a595c2e10ade1262594c471164f06842aa4b1f805600bc58f4b25839e15ca591c19703220cd2590c4ab0a3e14d43894b1f857608a235dc75d0d76074a58ec55b0aba225258dc3a30736223a58cc45509ed2c5e0e8896c962b04f427b4b1384d60cda545c27f036208ca2cbc333066e0a5434b453d8c7e0b72272c41307490e2632184e109ca0e242cb853d082a2a2a446c1c911192b6e1a18ada961f157416186429617155c2f88b0b0b012c3601d8b0e961717c43318447161a00ec3328b0b0306155c2e18ab90d021be42b8844716230df41df4b0f91362c0a586c5f10aae170c31083cd0ae12c2e14289f89613190c17d82f90ac203e407d8882960f0c5c1734b05831a041a581c4471603060c43f4aff85f60a1417e4afd818e0b1416f4afb809a0fa244bc55f112d2be61d688e495ef005400b803e95eb14f448d4af38726128a578c0a101360f643df4aef8a7a198a576c1cf12d92ba623e84e095cf132c5524ad9854e0832568c1af04aa08d2566c3db07160ec2166c0f905992b1e0e789769587198c4bc85f110cd2ae6050809f0c492ade1a98aaf8bf21992553c1cf157125ae2af896a841f084c1078279054d2a8e0318708953f0e8c2e28a7a953314142494a8981aa274a543c0d5092d29e628a8a7786821932516c9f31522253a4b3c33f11c7172c32547938422083c12d82a68dff12f416382fb14d6120405680b515e61252351c56303d2160a33dc4a30b330e34150c4250761082e56c8003806e202c566803710161f6c3d3876f061e000c55b885a825f15340bb8554821b11b420f8620800700dc43c80030cd600dc43c880b061e1f6c3d382c110ee04340e78a9f04160cec27d851f10ca238c2998537109e131423785550d460f04150899f0c49043601b880b061e21dc43c84890f4e1dbc160810d0fea073c54f82e1067603143c98865041613ec4d1884f09a61664118812f0ab6157433d410d806e202c18788770dfe21e43d3876f058213244ac81cf05c2082c27d854f0a9a067c08687450542084a105c30f0582) (ReplayFast.packedGroup 6 0x21404483ef167e1c445384943810e0214044834b0cca199c2f385310a6a29c4279832f0c92251c2da89428ddf0b343ec87b90f7a280405380a5010e021444289c106c614e4377830306e11bbe1a882c70a1e1dcc04c87390c9229e45728a3515a50b3645b865d0dde1f1405280a716ee0dc43dc83150f620ddc33587d5174e1eb43b9809900ca1ce41668ba5039a071c17680f3017e0ccc3de888514022adc2fb8aba974b16d45d242cd8b6a1bbc3e280a5014e2ddc1b8830306ee19ac3ea87b9062a2e9c3d687730132019c39c81c103ba15cc0dd863d0c7e0cc451987bd110a0d4455b85f705f60b3443f4b77916e2ddc2da865906ce0b9c0e08ba4974f22dc18b82e70382258c5d2c8c30f992dd618b8b348ddf2e8445b8b750faa2e9424487cd0aae17c446189150b06188c3108aa106fa09e412d8205054a11bc1d286ef0da92e965d087cd1747155c2b84ba1916e258a5cfc01b01e12e760438085011214c429a8a710e2213ca5cdc421083615525ccc53b0d352b2e29c8aca8e23102c3884b978aae160a5cac9c714e12e4e2dc8559114615ca5c8c501128d2e3e2e3894e971b08a411381b903c11c4604280650e22006412481468e23021c0338711028a092a1e4c38f07912e2e0d685729713092c30b85ac970f1464326439d8a2e0e742494b85869624b25c1c5f90d192e0621f844b0c412dfe20584f096fb0fbc27849438b5a1f4248fc3111286035448f4b7b833e153a5bcc7d916ef22dc32e4b758cd619625b9c145066d2dc635280d896df17343244b6d8e720264347877316da07a433b4b6d8ee6026439c868f129e19dc36482c3046e06da5b5c5b90ae52a8e551847096d3141c3244b67828a13da5b2c2bf0f712d8e1ab85f90cd12d861898045021d274e18789d296bf03b42534b5d8aea18fc17046c781061b1c0fa4b5b814e02941b84b59857618d25a7c5b70b3d25f6260897c854321f41504b45904221044c0883a968309242d84b3f8a0214d42714aaf84f62aba2cac4830b29058e0b18148952314d425e89c709260e8c1d08ae90cce07942a6817b0512222252fc4e709be05ec0aa8a5e916317344584465952215342a7846502b219f259cc7b9002a004c00b87608ad313042b44b3581da0ba2599c029004e15e2590c715059219da57bc7ad002a005c009872c875f0f841d7400d801a2bda50cc00d143129ce0068a72955300345544a47801a291a046c00d011929160068a4481170034045403f801a00fa047c00d011d01060068040808700340214905801a24124f8c00d13e122e600688b88bbb00342ee493b801a24ea49bc00d126d227e006889e916700344594075801a01d2443c00d110d28a6342804a938b190c3248a390702144c2878a28929310cc1d8469f876212aa207c429081d1a5e2e188c28b2f003439b89c5003e02343b086970e2e1a7c2cb8a8f1642252224ec16d0a56128424e83e496431cdc2d68b1f8bce2212547c2690495165e2cb82e69293152c399469f8e6e2714547869e8d2f165c39b89c5003e0b9c174800d01161c4434b865d02da25241a58b2095ab12f424a4949801a0ccc198814904d2227a34bca8f129217ac3994597801a165c39b89c5003e023418b83670ec22b5438b8b1f066219745478696963f0034199808b0e222c7c0b381490662227c598c26905d92c864708726963f0034045816d01e6147c38981490a6a0ccc4e087168b2f196432b85970e6d271633589c51603177c32b49c58cd6196400689c5062a1c4433586570bba05b40ee82ec82d705ac0d449c58e2219ac32b800d0bba0ba40b6865893430c1c4d047a1887e2c0234fc01f0e6617ac2da80330e1e1b9c2ac89790cca060c31089070ae615c42cf88bd0c4606bc20b837f05021a04041887f0d361c0c366867307ee094c167869e8b2f003454787330b6a1c44019870f0dce165c2ee801f0ab217ac31087a10ae622f42cf89790cca25244838417035e0a041bf81830e2e1a0434d83230e062cc22cbc4fb151e1ccc294852502ce1d94389859708fa14d438b8ae909be199c4e28662951f00342e9801f0e22221c2ed85b50e6e1d84547871715ab22142f88726951f2a3c18a81dd05da05b40b2865906ce0cca547c2e70382230c3934949801a023434b8948935706c40fb488d87460e6c44649318a3e1972471c1eb133e160a447c1cd038e223a467c1c905860b82285c50b0c991df629f86668ee32c2c00f4769828e13ca3acc3950ab615d23a8c64112891d3630785aa8e9313c422e85aa8e7705d40bb86668e6b0b14321471585961ad624086428d53155421f84708ad30e844a0851b8c7a125a25ac50f0c991296283864c892311f42838494805f11bc312402d899e12a2015c4b507c900862238580802319cc581400d805a00bc00682ed0e91003e2f588bc801b1d343b886a90022003c006802b00421c6a018c60113a9008618e803100421c5436b86b5039e0c1c15f82e105ba05741a4806104ba09941098b2514f6156c0c0849114960e8426283d1034615542a985350a3512463748683009203541d24021801a003c008873d039e0c1c15f873b0e6a008417082dd03021244592863d0aba156c44a80af019e02b43b28aff0ea2275438985350cc61114273449182ba003400780110e7a1cec01085b504ca0d2436f86930b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x9ca5d5c4f309e204f45d4c40300e92e9e0eb82e695df17dc5774245848a00525d2c337031e05225d0c3f10cf924fe33288ff127d2e7611e83309433183c30880128007000c50c4a73800629ca523c003148d29160018a44802b000c00a40138006004a00bc003002d27c600189f09173000c45c45dd8006177249dc003127524de0018936913f000c44f48b3800622ca027c003009d0146001805080eb000c03a48878006221a5c5c26516a12de623f848111052dde0e888c304ca0b725b6c0030a42147403a4b6b8ab22daa2f1c00313e2178a5b2c0e916b70c5c1744b4f8006221c2d64ad78006005c56b4195832e065259fc51d09ed2cf62d885ab052e092a590c003002a004c00b871688a7114c1c7840c962f0074203824c960b04dc2794a91938e13f423e85f1152126d60c689b4951f065c54749dd89822772581c55912c216e44a386030ae622c40b08261113614ec43f4af386962402569c13d066d2aa62fd8818928716244a14a9786162032547c18f09e52a260f681f103a529560f18b969487064c06140a9889a02a2180c351058e0c02512cb0b103528864a786c9046527f6333866309be0a24222893e93cf203c163880c939f073c3fd49c980de14ba4dac0c1028d12ee1d084bb1391003600180130019224623f81c9112126ce4d684f909e2059c216852e935b113421182bc935324f427c84f102ce10c429749918006005400b80130e79256e1f483eb08560ed24aac39307d1254602682289287013411347b180061ec2485c2d112150c361868a88806f0b4401b47a58b261e9248fc5bd162d1856001816500e9184e30980950c29243631f8b209217080c10548b78986247a447c027111d2236013888c8fbb00e454b43c1813a0f0232fc75f0cbd1f662ac8b4e8eab12ec3aa47d588ba290a3d0c0a10f41139601d8b0284b30dfc27241b584b206d21e4c45307911f460dd8a8e8f9b030458247c587260f8a3dec003002a004c00b87268f73000c48647b1802a2aa23d6c51109291d463a8898c8ee70d444814739818a1262063c0c705c11c4632382de8ddf14e448d466f862a0b9a2b2c26104ba0832166c1bb03b9000e00187dc8517242c1f240a78742070424c80c505dd028e00c80f481331bcc1df40899442124a043c01d076902162ae8b8a80cf11bc032c5b70c41000e3e68089010e021416687b500ca1ec44cb85b516f2000c0448087010a0b343da80650f62265c0e788d5083e155c2b287ad09921dcc04c873914722b6c5858b0f0c86253c03182c5112a1c241be87590b02181453f8471033e14ec2a940038112021c04282cd0f6a01943d88997039e235420f85650f5a0c442ab88e3000619041c082dd05c2099406880c716da2e842dc87d880cb1ee40328089010e021416687b505821f342ab864300ce15943d6831112b228043b9809906a2270444282fb120614d451a85fb12aa21fc1c086b10d9615d40bc8ad1065901963de806500cf14e448d87cc80cb02240438085059a1ed42b287ad00ca1f6456d8a3901321ce405185cd1136019c3dc40a58c0e19941428b9680cf0c443b9809900cd028e51c83110ee6026439c86490a26226c3dc8067857e12c459e4065840602240438085059a1ed42b287ad0622029c05288b70f720afc258806500ce0ddc33587d50516031406a80c70f8a2e84034866f0c46028c34fc1d104ba0b72337c089010e021416687b5057e15943d6831109621dcc04c8739146a21fc255848f12b50a2e0448087010a0b343da82bf0aca1eb418884b109921dcc04c873905c20b7c0e88ba100d2028c3118627146a295434d815902c21a1c14540a38ee6026451289fc80d3119c2fb862080cf22dc1b3865880cb022404380850f6a1ee415f88b7014e0294051806700ca01a41b8834b05f2078c10f81c103c211ec170898d0032007419b80c50f8a05240bf84cd0d3d15960448087010a0b343da866f0aca2d943e281090ee6026439c87b9060e28cc377831b0f62073c17080d7019e01f4321848f0d561adc07e81a315fe242443f46ef8112021c04282cd0f6a0c1c5b280a7014a028c37781c1039e1ec410f81e313520be22b2c4cf0ac91bbe15f80a7014a028c17080c506e2264408f45658112021c04282cd0f6a22dc2b2466f8112021c04282cd0f6a12e425e88b70f8a15964e787b9057e19bc18d85650f6119be05380a50146049407b89e6859b1ee438882cd0fb21f442dc85590dde1f144a184fb0ae615c43378af28e231c442f38ad30cca1ec41a5831516b51c4637787c5010a021c04482cd0fb2250c2808a7109f61c442da895109e212b425189b312b70e4c2b84951859a1f642da864b1466250c28a85130b4e256c1a5835112a1256e3b980990e72199447f87cd1186181c130867c8e2316ac2d68711173a199c4e0834b1359250e37787c5136a0b343ec8649128e16d42e185cd0b9e1f443ea895b03ca250c1818367062a1ec43dc8b77167e1ef25bbca330ee6026439c8a79110a0b1c4a78a3513a9250e37787c5059a1f6405380a5010e0214032808906e20d2c33382e9116e14c429a80e712861da453849b5814a028c25c84c913691bbe16687d90a1e26943ea806900ca122429780a50dde1ee44a189270f6219244a385b50fa22cfe19883330e2216ac569c5e713161f32388c129010e) (ReplayFast.packedGroup 6 0x5fc612c19118310ece1ed893b0765307e3d28c250cc50f6e1ed853107262fd65f78bf5183e2ad655a883e983f307c1a88c3287b7303c2c48c0f13520e4c5f783db07c212dc07b8c31166b0c0c5288b3514b130c65a28c310f82307a619c7a51075307e4158a4f0f392eee2788bbb1279303e2cc83b1086213c25f0c51f08f1051e0098146977713c461c8093137928c6319829c920312d442a438b871617c42f58866871721a42fd886e85430a54147827283ff0a84518890103fe13ec1c98be10716147c5c24901871a16c4603887d065e13e40cb8bba87170f7c5f08a3107160e3415089010c260d7c00b854108bd2f86518838d054207fc5f08b6d181628c45f083a903fe2db41c682a1072624042c782b716da0d7c1a589d7181e13e41978273038215d2605c2410b612f8649b8be113512fce22f801697c328c41c9819717c2301c43e860f002d28c60ff8c33086228c45f382a107262db428f84fb18162e124dcc877137221e25f3c589076128c6518858c9203065c4804bd990ce20145ec882a946307fc619851f16da12841d782a108620e4c566835f06c20ae461a8be717e609045188c1e986b2db41768b7504d20cdc27587cd8f9a12da619c47903fd302e60382410b5a16c42048616875f126c1d74bf98612229a3eac01b08161f525fbc83510b600dc4094bf182da0bb25ddc45d002d28c611f8a3100290a8615081ff1776065c2748c3706c52eee15081ff08622b345dd83e1096e064c5f6cc0706c52eee21883b70b32148424d8a8e970b30343248b0885430e4c1a581ff0542147c5fb81ff054210c4566852109362a3c25b89bd03262fe2547c4b7136a13e2480c093031e26f427c42a183fe0e4c49e83df08f2006c150890109f2065c298889f151e005c22e8c0b0572277a547c89f051e0a545f6827292030d2c1c98bf703fe11e449e801b0fab13e4150c167031e051a0ffcbbb151e0a845c287d518662fc40ff834b186a0ea44804c35951e0d2c2cc8c3b08ba005c61a4b8585422fc40ff8b7f11562eac12085ad170a1cda5ddc2a117e20d2c49e84f1187624b45dd4c3b8b5e0cbc27b4c358026240251bc03f096d13d651b801285431f540ff8bf109ea2a3c61c8c3500262c6422e8c1917fe0a8261ac53103fe2fc427a8a8f069630ec1d48c349877166427b814700de2cf2150c2a10b5530e627884f30b3230645ff47d5980e2fc227ac93d09ea30dc3bc87d509e11de649e8778986f0a6c2d5490192021cda61ac6670e6d30ce009845516cd30b64558c2d09e130c6438882f10d626044044b4590722d143fd46758cea207a617c87110f225e443a4c1184162102607c5310a8230425f8cc0f03fe2f340a28c2d09e219745f84c2d937a0e340474c0f8cba303a615c9cf101d2aa65548816985320c4183881e9823199c5de4c0f98220d2c1c98bf7181d2bb62dc8aec984f21c4612c5fb10d5308e18c82e8981f2f340c78c1909e210941c68c0e9843150400b4c1f83be09ca60ec013003d1de627b801700261de41da4c118cba24f46084c1b8382087a605c34b1815306605f8c02982f2124260885487bf0f7c21583b6982710ac31c41ff83fe2a3c00a8c07182530560ec8272982719740ff89bd18232fc42784c0d8f323032607cbff0761303643885b710e9302e3338c0990e61b0443b4c0785360a542d64c05897a216a27ac197031e13d2601c165028d3006105883e97ff0f842534925858224925fec5e90abe26220ffc1ff17f7024c5fcc09506c52fde2988bf58cce2fba5f9c9d70aea1e9440c81cf100907fe32e81ff08aa2d045f8c39317c32bcc5f7436586ce0d9431c41ff97c22c64197801d09e20fec20483b10b120e4c0ff4bef8f5221e20ffc09503fe06fc5f6c1c117d7275c2ba4995932a207a5f4cbe910f126564ca880a97d3202c51e8b25103d2f9e4358809130a20725f2c50f09252f8658c832f17c20fec09e80750b1a07545f1c2b504e52f8632e8393168213c458485310696199c3d44bdf85ce0bb418c80f297bb15642ba4bdb958e1ffa5ecc2bf114d2c2643a86c110e11b6647984f08b372c2432183570b350e5e0b684fb0026005c59c839717b21c5c163894d0e5e0ba418a871b0db20d445de46d98026005c4538726872f2ef40378167066e09340388333069613ec00b86490cca199c2da85e70a6216ac2068b3900de053400b801300661c3c373831d027a13cc27d889f0a420ccc0b689910eca0d2c25e86670a7214ec5ec86651296193413287270c0e21fc36c889b068e0e5c15f88a111060be25ecc303060e0ba43974bd78b9a099433e445b8482091c12480710806116c5ea85ab086a221c27b8143028a2ef400b87bd0ee2264222dc4030482150422d88a51755116e2018241049223dc2a0845b028a2eac047843107212f5603a8bd3880629121a6c34d069e21fa5e8c31505dd2ef600a8bbc979f170c2b94891918a228424c889109252f3658c89bd09ed2f2e1d383e708460e425d7cbaf00e92f262678b5e978f133c07684a713e22f160ed82ee97871a140234bc181da00b25dfc2af043d2eee5dd819708ba0a6c5dec013002e1cda5ddc45d032e0a6c00a4bb98682226235fc6bf0d1d2ede2058b3c93a30c4c4e84bb584da09da5d9c3c5096d2ec625e89708063180c0184baf81d20ba25d6c6330c5a)) (q (ReplayFast.packedGroup 6 0x219a43dc4d310f5317e30a84aa98bb2044183882298b7204c183882498b307b418482fc983f03bc60f4c57867a0b041934c558ff60c244104c5389ee169c19b426b84d60cc2628c38b0cc9313e5b684f2989b2134620c50f108530862a08bbc983f2db42554c1389e613c409e83ff00e92fce27d88a096fb13ec5be4b9d828a0cca5c2c531049d276e1c589da96cf0f0c1c84b37862e2eba566c611166d28de6038a228e9b10243a649c989f62db4326854f04a22d9a4d4cb8b0c99184e1a1864c8b23275436782a6838b07140dbc2c303d206da202c405002d117e03989c8875f12f42c842ab86660cdc14a824c842b0afc4c641ff802e050c27c41df910a20920a3c147127a077c21883af135214941db83e1159a2a3c0a3893d03be10c41da83af135213e444f83df159a07fc6058143146e1634309845f002e0aac10a4a37828e24f40ef8431076a0ebc4d484f90286227c1ef8acd03fe195c3148b9d066126a60a383af1351126e3ff81ed1049051e0ef851f09f607fc1c9849b0b160ea40a38b8516da302c12084ed0669126e0ef8b6d0a42126c1d7843103fe2b3451b838d075213e4547858f02862fca5fac4c510912fce15b8939066218c43148b9d84722fca51bc3af03be126c5b681ff028e0ccc0a28b9d1203010c51b4419857209ca1d7c90108320e4c1d744eb849e21da20cc93703be240427581ff07260ccc20c4b6782ea1192526c8291466197a141ca4d06120a0a480cb6703be13a4125890096cf077c0ff814709d60cca480c5410a86005a3a4c50f104913be198828d06e5077e277838d09e219740ef4591898a210a0efc39309de077c1c68749083314c45fa4217855e0dc410b829c852f204c0e787fe83bf1974277838d09ee10640ef813d0a82005c0ff890100ea0e9c2c882af052d240611c8330852f19b449c41df89de0e343a4841909ee0a5c09e81ff0726077c5f78331072624041d383ab0b1e14c40c389270336307c4388c170a1e153a480cb6700e9077e319862903fe0e4c0ef85890a82005c10a807507562fbc29881871202275c3318aa90aea15c416d8c270c731e943238c170931085611c821504e5077e00e858f03be0e9c31c4b678472308231cc54100ea005c11c8bac852f13bc1c684f7083204f40ff8297074e01d4198823904ce117400b429783fe163c2a0801705620a5c198445d889e117431c429784720a5c60980748e9310643a4824b002d13be5b3814703fe1a842774c3b93aa28e44a744ef98762d9c0a381ff0a62310427783329877051c5b38bab048207fc1984b67828e3134096841916ce07fc61d4c4d828e2d9c0ff8b9d18592406480866298970afc5a64c2d89e213cc212813d00e92d9e0a38c2d0a6204b45b387270e66270c39b4c49860e1d82620cb67188216aa623c819100a20ac0e789a0988b27545164c43958e1fe210ac2150539303e60788569883179c3318736987f12b42784c3d8a1e215261dc541002a090c1984c39814a19f261ac5ab0496185a619c08d011e022c23c4c3181263062607c50f10e92e26287886a920324042fd886b096a214a480c90110e1286e50d8b8910752f9e41e803710352f8641d803710310306060803e977720fc2878834971325e441e4b3181d6129a3a4c4090e912c8611d82ad04e50ece1d98662946305ec09949b98c4a097c310432986560ca4140823492730dcc1bb831b141524ce2ba85710b8e1afe35f81d28ee3125c0af8492817b02f401f429190561b044164147828e2f8432e424b8b560a5c2d8418b860e0c443f141478316150c0a3824b0b16062c3368290876703fc2f8882d138220f207fc0ff10710a462a0847907c20ecc1d681ff07260a442538b6d09d208ec2d842918a8211e43b8829088f3004c23c47718a6208ec2d685e70cc616763fe89b888f326443de80150ee22ef2148c07501ca05a4148801517110a46046824505220dda1d9c479076a24f403880730b39062e0a3824b0316162c4d483ad07c20ecc27d84a116da28c449989389463076c17649eb8636048a49cc87510d621e455a88e0876713c420484a718720ecc04886169267269441e894d1035092e0a3824a8ef3076c173471b961620b21edc2e904360bb21d7c5311812093e1c58662849730341c989d70ae1062e2c68147828e07fc1c9824b08620ebc23c84a116da2b345f382b907b6093c38d862906ee24cc0c584b68e3704dc556808b020a030a127c47916da0ae40a381ff049e18a41bb8373062e05aa127c47916da128459885ac8497051c1c9824b0832100c49e859917ce0f84127862b0b520f6c25380ef01ce01d460a808a849f051c12584190b320f842018be7127a0e4c25383db01de039c127424b828e092c5f3858900e201cc2128c0f0b3b13dc49c80191679092e0a3824b0bce18443078bbd0ef223cc61c424b828e163c1f089eb075a16b4253865508120914125823b00262ef43de8b210e36082c5af876114a21672122c2450b5927ae49e85aa93cf08fc2d84137826e0504127c24f00e90f6e10583da849701d412580e5011919562788c2509ed0f6e61588d510710ece2798c390c2a02fc127caad011506464f589e682ff0d44412414787b62f845dd83b307c205fc1da8073127a13dc03889390032093c2c481ff03fa06442a081470caa18a4518417f979a) (ReplayFast.packedGroup 6 0x307c03a45bb8c36163c167825f18fa0a1c0a38c8d0416186c1e58aa70cc6179c5e98c2b101e300418781eb0aae31dc46b811b15c2322451c81090d2616ec3474c8d828e0f2c43d855711ae31dc0f5866706961db455a866706961db46448a7509921eaa644cae10236246c64687e5099227cc63d45bb8daa1a1c02485ba94ff27645b642878b1e0b3c12f8c7d0a62133414385d716da313c30a84a6850f163c167825f18fa29fc40184cd0a7614e4435875f0f2e1f2c0a38c891072082c53c887b0f02128c3f6807509f60c4c12886490b9a197c5418665050e240c4144c89828e2f4c2f3860f0c2219943de834b02860cca63ec5d5080611dc1d6851d086d29fe167825f0a6229fc2eb8b6d189e18542ab8993095529fe0a3858f059e097c53f8809099a14ec29c87af0ef61d0c08d80a510fe020c34d86e50dee31f43fd8a7911361e04128807498fb155c1e5831d17a6179c5cb86650b020d6c1918c0385e6190a53fc1470aae163c167825f0c36235c63b81eb191229fc3308581131220bc570811b0f6e111c0c180830dca321c1ad4a7f8aae31dc46b86651806082c6008aa7101e2b8451c853b14fd300e33285e703d6155c63b88d70a6221ec09b84fb16da094463e8c8f0142027460187aa98fb21ec29887f3099a0c4c63e882e991f23fc1e5811b0c9a14ec43f89d511361c1453c815908e2300c3f24c8997a6179c6448664980713242aa413789e62dfc63384ab026e300a5e9c8e516da090464785ae84bf163c12f8bd3126e21ac429875f0f2e1f2c1e5861b171212f44f9894b0cc6199c0f285cd0b9e0a2463d4bd3926e2f4a56bc01315ad10f621e8580991f13b419b4c478a9e153439d89d50e0a11c41d1841b0ae12f4e12f858f0796186c5e987430ef61ebc3ff8809097a27cc08d894b014a246c2e78c7a97a7097c63f825f059e311c5e98858991b046c5708a791917246c541866697a7198c2f38bd30f1e1d5c331860502362b843338c87106a32261a5876c990f29e45414c858e0a11c2623c25f0cc6179c1678c4717a701c45e94c478b1e0f2c12f86630c0a199c1678c4706961db455a4c478aae31dc46b8c4694ef2a0c28c8a76988f046c62389a898ff29d44cfc4bd0f851db61998331027a31fa12fc9370b1e0f2c30d825f0f961e5c3af880310a621ac5c4894b0a7214ec25e864d0b9a173c3b68b2904f60c24414427b933e199413d828504192ca60e3856f0932124c0ae89568edb1e5c3e589d50eda197a12fc58f0796186c12f87430ef61ebc3ff88090a7214ec25e850f0236252c05285cf10fe2754471889b0e0a2ca212fc58f0c36097c1848313104a20bc0f58ae1190e028404e8c84990f046c2ab8c7711ae0f2c471c5390a7612f428789d5156619343b6c70502b2126e238855484bf0f2c30d849b0fae2164471876d039a097c10681ed105d126e6438ae1023607ac2ab8c7711ae0f2c64485390a7621fc4ea889b0d061b3c3828515054e11c432681590aaa1324024849b0421322657083cb11c707ac2ab8c7711ae14e429d8c7311c61a6a643c0a1013a1f0c642c4bd0a1e1552641c64909f62eaa0f5c1eb0c0e2e5a640c4210ae131fe12080748237173408d8ba298ef00ec01c8584988f155c6388ae111ae073c56c85751136253c347839b0dea31dc3ae87350ced2a9e3d9830f154d2e1e44f8baa95b30d145c348e38dee31da167c58f0c36275c47182cf100a2b64623893b10e2219c331860712361d8c3cd87cf07962b844c9887b0fde13244f98c7b16df144c5b74c7b80c6226c384887f08e21cec2a949938726264c0a34c4793ae24dc62342cd84d20b32623c85510e21d8c3cd87cf05a231c44d4c4bd1296143c4f98adf13512b66167886713ae163c49b8871100a2b646238531100a31ec40284cd105631f60f6858505fe0ee407b84b698f719844c4882a95b32b64623c30910552b6642a80a515c21d8c3cd87cf0c36311c47f853b18e6020c0e381e90daa2b62623cae1188d31de00481e9077e1612638c3a30b9a15c2623c8550ec61e6c3e78661188d0b3e47182cf100631c463b875f0f2e1f2c1688b6b0f4a251c4b081cd083a058463cc67f0dba198c333860115060d1a638c4d718e231de49b886a98eb051c4724c738a760332638c75f0f2e1f2c5b587a5128e2584130841d02c2018c4a78703116a22ec29d8030916b110c5ab42cf8b1e17ec1678663126e1ebc3a188090fbb2dac3d2894712c225ac05288cb04c210740b08b0c859f275c1e588cb12d6235c2fd8b9703da198c3db8183088e07b40f5803901061a6c37286f706b60c8c16786428647111c1c383be859f0b3c19187dd070a22d2471c93711c531b63318bd992d6111c494891f113a232c0c18285161a020c43f8aab01ae1b94467835b157e260a471cbd90f461f5c43588711012309c40e8663172e07ac0f688e312d52f666368bd898df1bac1d248e39196111c0c1890b0dc506de471839b097a143c51c88a10d261a3c3668677046e06da623c6630b021a8c3328447030603325ecc80510320c3c4eb8b250b9e219c3b1879b0f9e311c4158bd9068a26241ac8a7f8c0a29fa636cc6d10062bb440b4c6d8bf6198c2988b7d928e2df445d4c6b8786010a634c8390bf620ea633c0e7095531964378a8d0c41318e41e888510593186402882b1312))) (q (q (ReplayFast.packedGroup 6 0x26a2158c25f019a010433186670bce0d2c3b6807117a909566268c4683630e84448413b8932124c06b8956819b175c3bd40418082275c12f85890406135c06687a30fae21ac438884d184e24a44b588cb050a111c27283bb03061a6c36586fd11a616940d881f506a22a2c2de82550ae50336066804104be275c4c98589027616241ed883b15ba1f3c3cd876310ce20ec08d80a50a7214ec53c867c827714c41ed87cf0f361d8c433811b014a0f4c5b68c4f115613c4609813d02861ccc03a83fb002a0ac40fd863910322b6c09d463983ae12ac0768051154d0f4e1ed814107a50f6e29885b916fa2ccc2fd86010f961e5c581884687a709443e7879b0ec6219c5218818827714e429d8c3a819b01044eb825f0b120f4c066876b0f461f5c4358871109a216441f8419125225ac46588c50742227426085bd027503364eb8787019a275c3c38c7105a20ebc1ed85390a7629e4338894b123a1f3c3cd88670b9e30e21e9c04113ae097c2c483d30ed61e8c3eb886b10e2213442c8419125225ac46588c50742227426085bd0ee10f4e3c383d3019b143c06643d38f0e31c418e82d1075e19c4287894b123a1f3c424864d07420f4c31c413b850a06b42238b0d02762b8a3c3c85310aa1f0c3ab87dc8ee30a140d68b0d09ca04ee55f8770819b251c326884910aa305c40c88c507420b6c24c4041808222e42eb85b5019a14c412f8589040604ec5b68c4f09e2059435dc599095504ee0a6813b083219245a18bba82772ccc35d83db0c96192419f85390a76143c28988530f1e1f0c61c40418082051c06685930a62097c2c482030c36086c09d876b0f4621ac4268859107e155c462841904c61aec168874d8582072438e86430eba108438c85d08d772164426886b0aae2314260841904c60e8441f87d70f461dac2c9861b09ae14e429d86bb14ca1dc44cc46bb8c82120435d81ad035e2e5c3308607065a0c9c34881531591086e5b68c4f09e2100c62f413b819a01044ce853104361d3427d8bbb02760e5c12281710a7229e4287851310a61e3c3e18757102602944ea8adb129d1d36326864904ca1e1a10dc041019a14c412f821b0e9a04ee27984f102762ea23a6c58905a20f6c4ce85310a7214ec3a68397048a13cc0c78185124d1d364ce8a790c9a192413285cd0faa25d458282458e9a091400a44698ee21a4a1edc833106a2eec41c89ef08d2193210dc25f019a01044ce853113360f6c201807502da086c5f843db89f202fc1ed421b84360ba24cec01d176d266e06684fb0c9a097c2c482d10c9211a41a085cd04ca14e429d87d503ae2fc44bac1d717bd1f5639380330e1e1b9c61c44698b9a0ebc41988350e9e1eec1d0849907a705745c542458c220912020c06f04a2051c066825f0b120104435884d0aae14e429d8769028220743ea873d015620fc16084c50fae1e8c3b5882f156a221418382f914d6181c4ac857f110621fc1ca889b08d20f4a3eacaad0bce2ad4332476988160e444ce8a448283076c33740418a6203340a0814704be010415bc4f3056e02fc25542b796fe0adc03781d50ed1010629880cd0282094412f84fb00821e1e32686490b9a14e429d84f5129a0d0440b87b30e8e1dfc61c44f58e9e203c3c387bb10f620e2020c1db13360adc020840b0faa1e3449c84f882830334298825f08be2dfc0378bff0ed213cc0a08a1912ea13d25ffc2b703a901060ed81d500811da6045876892eb08ec2d641d583aa08fc139471d8ed61e8c435884d10b220742ab84c10742231424981c9090211fc33b875d01121c7434184990ba203544ba4ad388161dd2020c03d00822a9e18a821e819b14c412f8589019a16d42eb85bb083216d4641441990d621344f78858837f100c5a040cd8a6207fc12f80cd0b7609040df841916e6075439341bf8a6216ec12081bf0a6216ec3bd824104a207fc5b9872f00661b9c387873d148714e429d811b10f728e461c40cd84be16241d780cd108e214c4358b89074219342498499018a01f40e082db05da205a066c25f0b1214c443d8aa7019a2eaa1cbc50f0ec903362ab8c7711ae14c40ff8ad30492091c1cb852f080613e40a2872f0eca1cc4387873d0a7214ec46280a515b60724066439782da04f427c840914861cf4045839694872e74521801295a72b4c29784030b612a9e12f85890a6221ec0ff8aa7175507fe205874d159a07fa553c25f0576155c12f85890a6221ec18a8187154e09245ff840312421cc401e8041183623125ffc07517a705b41744aa794aa0cc4201834b125a16ba52acad300e921ee1d7845f056e1dec5bf887b108e214c4358b89102e0e84249864d09320b6c03e487b8482155c43d41bf83aa2ab40df85e714a921ee43d818692eb011c20d83d890f709cc5b981c103aa2314398477b856e09040ed82728e13018c44d870910fe11c44ba45bb96da2eaa167c23f18290a1e2058b6684bf163c167825f050e147c2e98c74850f163c167825f050e175c45c8b6d0b76082c43d877b107121ee2c785bb04162db42da85570ef6203c59287fa8ef704f462945bb96da307c0778bfe850f0a1c2c782cf04be31f42dd866706961db407f45bb8c36163c167825f18fa0a1c0a385bb10121dec10587fb0cc6179c5e9477b8f5e1dec3a183cb10f61f7c26489f30236029448d8c7b04a2) (ReplayFast.packedGroup 6 0x15042a1805101de29240ff8a3d0ae6070410f87b9124d07fe25580ef117207fa0dbc86d0aae21e442782b710b606dc40f831d109e21e42ab84c5116214c43b787db09ae15042a18bbd04ea0d7c1678a3d10e62fbc56d8573072a28b40e486c90df61192167c32f173a1a8439b41b78aae0c5419082e71726319c52981d7036e21ca15bc4c50a1e0e84462864d0932070406282db17a2207a10dc0b301b507fe2558c670a8603bc10d41b78ed21cda0cac04110f221b42ab858f032a21040db81ff036106de420885b0a1e06dc32641958b1e010443c819510da155c27a81b1932623920cac0a7008221b42ab885b0a1e264c4a38873032a06c409e81451172086e3b482450e6d06c60ca833306be3082053c937014d04de335865b06f2069c2ee40a7808221b42ab88790362210405382cf132604dc40f8b43129a16d451e84fb056e086a09bc04110da155c1678993014e06c443c8315064212ac0778b93026e21ca190c3150ef22db2167c041014e12240d8884110f221b42ab858f1016082c1e581ff13262b8425580ef026e21e453c876f0fb628f44398bef0c961924289868f0dda09641d285a307020c843214137917204da0ffc0410416163c43c886d0aae13ec2908b6d0572264c4a3864910e616d43b481ff059e1cda0ffc0e703d3133425440a7808206c4420887910da155c42d84bd0a1e2534326881f036e162418a80a6836f216c53c886d0aae31c43b787db067e253c3798649097a1e9c2c7880b07962ca42ba839b036e06fe0f486a3122211241df41b78eba19e444a41b1808221b42ab81bf103e06c42208be90b1213c41f7884f10f221cc48f8a3d063a155c3b787db17de0e7c2b981c916fa28e42d185ff144106c6020887909f606c442d8b6d086e175c12081ff08d106c627d8041037e0c7443c886d1852251c2ab8c71097a207c3d3876f0fb62b6c0d8884f0b12202c4ca81cf036d06fe18e804110f221b42ab876f0fb60b440df84f5088228f4439864b0ae609845f78947083a14545a844f590da155c27d852116da264c4a38873065e22e4120846989ea0cda0dfc2d1063a010443c886d0aae1dbc3ed885b037e110451e887318e215cc4a3896104c214645a841bf8082216c43c845f037d029e42780a7118906fe02084fb128e21cc436855718e20b442348589109e27bc2e781bf096911a6020886d10162b8427d894710e6155c63882d10c9a06fe18e876f0fb62d440a688b903fe053403a8427037e11a211ec23d03b22eb227ac4ed028a279c39b446992421cda09bc4f1080613cc5bf8147026e18ac2d484ab18ce185460a873688cb08cc2d085a30bfa0fda220c8ab16fe1cdc0c7c2490d420cdc0c7813d1172091221bca3d0c910a5614a8332829f053c3214419803203ca1fdc31503b6087a1e9c3a115e10e7644f84e91815010649b804084bf1a0437c832284ab15d420f85d082ab147c25140418082055412a825f0b1201040aa839d13ae0f4c3e587970ebe211c43388390b7222c4158896116860d0463c43d3808205541ce89d71236046c46b8c770cc6199c2fd8c690f9e0f6a1cec1550082097c2c48255063a275c26b839d0f961e5c3af884710ce16e4262857313e622c43d282b112c2198c63c8395145a180c30081c90d921bec11983f70b450e7612a89d70cc6199c48d85fb0c0e1f3c3cd876310922fd41588a2d13aa0d6441542b18b9e15cc130864a84ab309c33141558562010412a815504be13141ce80ff0cce0d2c33185e70aae264c1e98ab51236155c63b88d714ea199c08d83db101e2b6c27a835910410f4e5e484ab01de195445c8403026e2924493439d94ea198c3338289073a1e5c3af89c910d50e7633186670512155c46b8c77156a29d44e4432f88161da409e852109ed0ac60aa804104be1624333834b14fe0ac4333834b14fe0aec3b685d508062cfc21b863112710ac60a38599162a22e212ac04104be09542c488331382208a12ac25f0b122134423815500820954408811b15b628e43a987bf129e1e2c48d86630cce181c4ea8359104509560668b6d04aa17542018147187e128a12acb6d0eda295403a832f183e314c0a341558b26010412f85890406186c158839d04aa164c1ce855702aa1dac3d1884d10b2106441f881d118a098c3a641558b260fec48d83d30f1e1f0c3ab883510260b0419e811b129a2b743338ae315061b2c0af815505c6072419443d38aae246c26083a1118a009c08d894115e231dc33385cf07a629dc40743fb8ea61e2c3df88331086204408d8add15b2322a1cec7cb0ebe211c429886b102e130456d8ad90cc6199c144839d129e1c8c3048449088227721cec8b10c7a0e7212ac5930b12080c30d855704aa1dac3d187d7109a216420c881d09820e8446281d103921c7421085d10e321c7c3ae846884ab155c2c4861b075e235c0528c77123631fc12a81870236155c1d088c51282098c1e989a884ab095442143d395b207244a7875d0c860b5c24b42b18b26010412f85890c360ac41e987a30fae21ac4268859083220fc2ab891b118a098c3338ae30e1a1d542e843d38562010412f858907a61f2c3cb875f108e214c41c84c115ba198c333828906aa2e24232864c87a70ac4168804104be16242ab891b075e046c46b8c770cce29d41e9883507b72b7464343d38236)) (q (ReplayFast.packedGroup 6 0xade3e987670f3e1fc4437831118d90a2e18880d5128a233c55f8ac30dea0c8a143c81b0b522062082c0410b1a080c2c583cb021e00ac0828441102e07fc32e425f86220b045008ab712b22d1c5a6898d04c215da0ffc7ed06221d7c3cb87cb09f6147c44f885304a207fc06a8945119e126455f875d07461a144a7804b0342044a10ec25f0cc5041608285fe83bf1f4c3b3879f10361fc442b883d0622130c06a82c10c86053c16f847f090207240e8833b0cee2234347850d0931051e4d682bd08a216aa082c10f113e094428f84fb0aae051c01584410082162c2c68287056a041425c821d0be20a2c33189f90be22ae448a855718ee235c1e58203088e097c15b81c903be172455b8c728b9320840f98c72856f245422385f1157227e42ab8c7711ae0f2c46185750b8a0df41df86f50df21bac1d288a10ce607bc33281830d01097e223880f0a762adc442825f056d0a2e15a81d50482061c14982730e5a1cbc0e083110ea1087640d885711420a2a082c041020a15042748c34820b043c29180410b1a227c15a81d50b16051c14385250a3e13ec2ab802b08822404055828b052617241ee821d096e2a3c59081050812003233cc4bd0fd118e626487e0852709045b9428b8fa61e7c40d87f110ae0c4426480d5128a19040a78499038222341398959048220f20dec293037a0802015c0410b1a162c08784410516205c0158867071621a418d862b0c62227c32982b513b60dca315c62b0c631f644bc83ef0d8918ae44f85a9856a25dc0e08a0904e500ae268831b009a16a42ec88870a4a069c093812501d6059447b802a8b5301340a382870cba0c6c27d851f113e214c15a84bd03aa1c9c0808123024a031405f81a5092a23dc31e86410f7a2c840e08829060e053a145c0410b1a0c6c2c5804d0b520a2c2da8a14851716a4020858d0b16043c02684d10cba17c42ab820309f6147c291889f04a218ac25e8ab918ee27e41458461057a18942a6843904f21a62315c5f1030e077e0ef883480570af427b84f3127a00aa2ffc65d021d172648a828b077226b415e844f09f22a3c0a2808e8b5301042c584d1008216342c5810f088216a4437881b0aae172442b851f1326128a2e4c79f0ece1f4c2ab89c317b20c1c41645a989a216a42ab831b009a17242ec8887034e049c0b289930b020ee41f288f7057917260a3865d0aae148c44f82b5172e16040f183b9043e0f9423d89ad057a11442d745a989a2181c30285e710361e7c3b387d30aae0c6c02683cb0b5219742da8887029a069c09380c501d6215c25e857303a22af45d1853b074631ea2d4c79f0fa60f2c27d851f113e215c2ed8aad097a051c2d482870202007a2d4c123024a03140cd84990a9e15541d1853b111102661be8099129d0a2e2ab85f113260a2a2cec8870cb9110608780410b1a038c220446985ce16d44eb89b68883275c18a84410cba11a417340e3821e01042c68441062a0b9c0eb80e305d111a62da89b681c719742ec88870bb611a407186550816165a234c13d0b922952220c3150ef2227a17bc1db00e9043e087804110ee21e443685570b1a162c17b881f0b861dbc3ed83cb0b3a1a5c0e883218c960b4c4e242f790ee21e443682cf8aae0c544518bce821f01042c5858d05ee043a0ffc4c90fd9043e19081ff021e13d458585c3102e198c5a3864914722b6c2fc85131499043e1e584410aae17c458587f3103a14e429d831109922e5c48a87d70f46080c3328285059e1a6c34386f700960efc191810f06fa190c197c2d70ae90bde020858d0b1619b419081ff065e13d418d8b0b0b86205c17b85410a86199c3de834b0da50cbe1e5832f0f461f5c435881d105e155c2f885390a760afc5cb81f30d361bdc48a84378646190a197cb0b102e20a429c853b134a144c28a8adb1706197a0ffc81b10d221d419788690aae21d43cf87670fa6046c4c98adb1472093c333891b15060a1c1a581ff10790cbe3cf87670fa614e429d811b15b621ea190c31506420cbc21b846909eb263c4354469899a269427d84a7094603bc1d684658ef201d221bc32f131e06da197c3cb0fa61d9c3cf887510d2155c19787f10992046c4f982b1014a246c384432f90d2155c3cf87670fa60b4408d899313522f0442b432187960c841978437088321ac2e185390a7626942a485130a2a189c310864b04fa097432f4437862a0b441e582030aae17c4585876b0f461f5c3f985390a76264c550891513f220bc21b8859099a1de45b684a2886f155c50b81f315761a6c02e86f712660e6c1df432f8fa61d9c3cf887510d21fc42ab85390a76132408d82b1014a2754382894f08e214545934321809a2dd40db855709a214c41e58321132624544d9897e864321a405288690aae21d43cf87670fa6042408d89931782065415888e285ef21ac434864916862b0c33384fb10722dfc1a581fe859f0bdc41741fb83f62efa15bc6650c860a140d986c683ff1a845ce8c32836f21a44358853171226920cac85716162162020c9370081029e28f88e48083029c298804110da155c3b787db10f206542c4884f098a264c15b885b036e21044f981ff103e0cf41608adb12c2190c51686af0d92207c26b85410a862ef413a8c2905820cf446382df03922b4405983291462315a0ffc2bb0aae0c541908bc10956) (ReplayFast.packedGroup 6 0x67c2f6825b0cf90a4e149885a856f005c15b4733802e004c00a8732916b21644d288568cf3132433c44bb897620f2457c83d107e2eec4d248918bea2242455c82d060e206a452c269049922460f98b969077224441d48a38466168a44bc4bd106912ee41a84bb106522464a9883291132504425416b82d60dda43dc4d315f51f7615a82228fab244c435418b83162a5c3f047d1823a0f923d6ca0b06e11e7e18d89ae8f37067c3a2478f84b222fc344478b883a105c2a647878ab221c21f3c58d009e0f9a13cc5d70b7500be23789b9005e155c5cb8aa10b0209e44a783bd13a90cae518832a8eff03b4177477b834a27823b8c013002e00f23b4c83d120620b21dbc431076d175e12085d70b591d8e2f587d8880b0254049840509e11d363a687f28eab157c2d0475384e207823a8c839108220f4585883e885310a403a474d8fda2c2c3f8470d90621c3441447378b8621da398c817103e289440e4287850e214a397c7630f361f3c33e4305860a263214ac295066d0c3615f830c8e5b16e440c40e38c9a192c2dc80e288570fac1f4842b05791c9e4368877109e019c43942ab859619da0cac19510a5072e03a813d05550126341894f0092072c109471f8a221c760d0854e8e37199c1a586a08e33216c43c8a3d12951c3638d882e832b065442d40678bd2019a384c013002e0054398402b914200aa217c42f05791c0606b87ac8de729943018b4b1135180e2e381d111850c8601383208b83180c2e046b5809a1ad236fc4c113c91b4e2658b6086330c645e342f58c360bd2363ca7515bd085e2e3821682fb112c0be46c594ea1c2235ac4d313d5164604f859089df0d7c2774479802e11e20f7c56303dd0fee15a83fa838b158c0e245e3886a178a209c41311691a6604a8b168d13104c5ab4163830a058a31cc89b129e21fc0f788948c630c6c4a841ef8bea07bc2c1462b815e0ca22ffc4290bc117961148225055e08022edc1c105dd172612587d10b6103ce05f816501e516a645782e88a93227c138865688830a6410043e190ea17c443c42f5871617a443942b7802a3072149c3a1109d05fe0bf883485172aa440f428790aa17ec42d41df81ae077a13fc41d1901097e2ab881683ff117c27941b18abe257a0c9c4090bc906260c481930249026604c82a4835b0c540eb82ee821f100c452410d856a0dc2078c58505ea190a071cc3d10e10106080803e80230104008887710da043c2c682030b16038c439810d10b6147c22081ad13ea06c436083930956032c0788b1909ee006c20741b189a6128c1c98c08835b004408780410b1a080c43680e3021a24c442d410d90ee21cc2f485b70f4e1dbc3ed84bd12ee08746048623112e0e6c12d82a5035a1b3c36888950d7a29bc45081d281c70044436855700821e9c3ed810f0b16038c40f81ff0b6a221c0a68525021a06c442d410d8aae043210ec5f5172e09e431141ff821e24c40ff42178b8a085c4a741ff81c6004408780410b1a07fc32e4217919e0b843ae856f092d07fe43b886d113e094415a81d503fe210427d8c29042d04be2fa861d025e21fa10bc81f10b612f445087a70ede1f6c555802b0b8a085c0e4856f0275085e40f82c110b6155c0a741ff84820a4c449873683bf033c44641698b8a04ea086c02b058a1ad2082c33904b6269a04cc7010da900ae2ab88c3111a15c2008c04109ae04142da80110f2e21a401589d70716219c2b886210c461f644bc8665082e241c5578b5700d31bf43d0402b8882004440b802b0fda0104434858d0b160f2c087810503fe16d4034809910a60434331853109e613340ef410d821e004402081050b1a162c1e58441005607fc40b87ed10d216d4034809910a6221c2f384cd094e032c0b484f3163213dc29885430b4e199c3de834b042d02662ed831110d21d7c3cb87cb01aa233c12f8839175614c441482bf16c612c45a6898d04c22aea008c0410b1a162c1e5810f088200ac08281ff0b6a080c26b810d0716087413f801109120264318805f0fde2e8c48a831103420344264837d02260e9402586890de100461c585570132017431080110a2215244e1885484ff0e2c10e855704fe0a1c5e683e103bf032c253410d808216342c583cb021e110408285b50406221c0a6828b03be02662f888d711862e8c55c8621021a24540e884670131077e020858b0b1a080c0878441005604142da8887029a0a2c2ab83cb03fe264c5d188e50b6a1fc42b981d106221e7c3b387d3110e0534322885703be0e8c446831d0d262bf436f83488517155c40d8ac10f661d1c2b98623154227e412d80850d7d07fe2da820309ae13ec28f889f04a2176c4eb801103fe205a008c38b051609fc00887e90f1e1f0c3ab8855030e0c4441a86c100d22384571810d12b2226a145c38b10361ecc40c86391026022444e87d90c46245412788cb168e2d5c55786fd09c9041608781050cb90a1e472827f87160adc42b421d903618c440c4105808204141c589d700561104087858b0796163427d851f113e0874434862b10cd08761c5820304fe077c10e80110f1e1f0c42a88350b6e0b0436088cd11c21884034838115c6105c637421d8f661dfc48a821d13f109fe1c58287030e0adc008c8d7157231dc48a89f905161fbc25e85b70d8222f44e188cb114202141cd827f0021))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c31e810100860e1c2c281ed16710406320800d15ae02dc62c8b3880872ef40068ad70c82005c00a80130e1e1b9c01980430cc6246c333860706962ce4184818113821a6c38b86770662116c11581c50f69010e0068ad7177a005c00a80130ec200f6320863d131219845fc400d807a005c00a8013001a010c5de859713222ce418a86670ee20d2c52981a906ea249c336403d802e0054009800d177a165c18a803d0f6214d4389801111ce11e2021c00d007e1c240098017002a165c4c8839d16ea0b6a006c017002a004c3da8c49002e004c00a8bbd0f6a003459c804302021c5c389811f02c61ccc5de8665177a198c1a58011002e00540098531021e0cc430b8241057616ec10a876482c71ed4021811f002e004c00a8bbd001a2ce408087170e2600f43d885930cca0d2c1988011049a09a43ee411f977a2ce415f8a35002e004c00a800d0e2612c4387803d0dce00cc3d8811f056e0aec49b87bd002226443028223147227540e082dd0686046c4a7411f8d8a2ef2080c2bf0962005c00a80130e1e00cc44287c106a225644818a3511fe21fc35886cb0f7a05e446581f1065a27dc12b82348087005400b801315ee0c6c3da800d0e2600f43d88011020100365de8017002a004c01e800d09ae14d4476854506962ce44e0871700862bdc18d833302c605240b2811e8c2707941e0854e80870afc1ce818111da14d43318289002a005c00980430e1e1b9c019800d0f9208943b284b7099a1ef43848af5131e2a4c4ea82b7129e24ec4c885010c25085600b8015002600f43d8822704460c0c18a831b03821ed459c821515ed0e761ce84b9002e005400980110a8a24021cec39d098a1c221cec4b9002a005c0098043007a0fa4480839d0f791db60378241169d1b663358a26821f2ef41a5833104821db403a8403021e1b623b6c34b027a0cca22dc7bd0662004c2f385f10bf60adc39988f708b61db247bc3330292058c0b28927059a0bb216dc013002a005c3b28397074219342498499018a01f40e082db17a21ed23b8c013002a005c38786e700661d941cb84bd0cce28cc1ab89f3129619340f28bd68d8b17c43de439d96720e4c5de8013002a005c38786e700661514298839d0e1223dc490873c873b0f2c00b80150026155c59c83930e1e1b9c01980430ee214c42b88575138627042da82630e661c5c1ce89910d8a199c25c834b12b60eb43b6439d873a1972490c98f126e0ada362cb0b023627cc052891b14661b1455948f78aae131448d8571146602942e78c4485ab216c287887881a7034c24a40d9818a03b424a885a816311f42528649092609940ae841f129e19fc35380b101b20b5458e8642816302c459748e39052272c41848bf8e9220ba440ca4f105d1f6651e88788e3b218c2dc885e8bcb0e8442644158c92193420a81531715131e29a882688b314d4263442f907a245441c44239066131c41e42f78b8a2e3a14cc3bb077a2202112c5030e3902164618623010a096c10286be8433132445f41fb9422218c27e885883c30ee44aa4101844e089415a81e0807f134401f40978576250a01fc03f06360134091879f01be069404b810103f612dc1e189008203025c01f8bb2812f040401f804d0636048c07680c5012e295c22c844f0b1200441f28393032a12f424b847d10ca218c42e8b0b10c1025e01f879f034a013418d812301be07ec635804d063600fc3cf81a503f6108c10c809683f7075c0fd8014812f0404026831b007e048c06f80ed0eca1cf4287895b0b12025a10cc01d0a8a00442f28bcb05ed040601f879f034a013418d812301be03b421189750b2e08641e1810100ea076c15a86310fb200442a24219853208621efc1db0bc90a6601f804d0636048c06f80ed084625d41e18596843300fc25b4101874e0fa41f2858908e602f6217842d0cb900fe18d804d09a202f40088b750202108c4ba803f07860ba4173811503b6086403a8371074e0a641ef83e48fb30254227820107ca0fec1d38074855f195c21a852a8533040c08080bd002213442118149063601343ec82af0532087c1fd81d700ea00fc1d3840116cd1f660068363078a0cdc120824900ea00fc1d38a2a88470c6c0748411834e1a2a1efc3df0722108c22684108f7314c41d940bd8206308c268831b009a03b407481150fb202f43dc83c307d11f6600e81d7125e00541e2895a8f7302f41d38075056a1ee410082268f73025404882af044e1ee41b847a3978a01d2393c66706a222ba063c311058a031a275c47d10c910ee28f8535106d01a6275887910ea21c42f58787181a1e8c26b87d900ca10ec58485a112f21994344828100d113ae0aa84eb0e4d233608b84b68e4f21bc43b85590a3e13c41f7865d0b6a0e2c2cf44eb8a3e13ac39388cd11ca0e4c4eb8964919b147c32e85b5118f0e2c632472789d6055428f84f107de1d8a275c51f18120e4c4728873109e11bc03282f585ea21b20b9c17502e60bea0aac531185e14c427581550a622b0c4eb886d106221cc393885b05ea26242db83cb0b0225dc0328467043a3024311839b04b60a944fd83be82ab14c42758b8502a9228e34488a282ab14c443985430a822ef413a8154917f2f243fa41558b6e15643ed87a70ede147c3608573072623940aa884f0972133c237839f0fea154c03286270342) (ReplayFast.packedGroup 6 0x1c341338ab9110a1dbc43c886d134a259c2e18557112209fc311864b13122ee2217c795110a10ba396c72d052a13cc27b845500191cb60a188ac851f0a3c173471d8c42189c12d827d113118ae06d80050c5518ee2e3857288c714cc27f84630a99003e43a800f10e1139616388c088cb141c05842b787860ada1dec63b077a112c23287b111ee248432287dd098a17343ec80a50a761ef428a8a390c9a1cb40ae8b7513c622da1dec63b08ca1ec44eb88f7124219143ee8c770b9a160c2c083bd0fb2029429d86650b72173c3de87cf147229e427286e30e5a1af45448b75118a22da31dc8f7124219143ee89d70fb21d8447b89210c8a1f7426289f30fb2275c63b892b11ce19144804465924219143ee84c512461f6423289f30c762202232c8f7124219143ee84c50fb202942dc89230f9e275c63b892b0f3216d429a853b0e3a239c0088515034229e4326855502ba118448c85e70c6e0aec23287b51269246663b85810cca0f3c48c86e2924723dc4eb86450ec21f6243dc3c3075221ea490c8f713ae31dc32287d911ee1bbc1e5892b0b9a1e6430d85b90b9e1f3c490849b0e761c5c28a81590c99248632287d911ee1bbc49584c9097a1ec445b8b750e5a28e447389019466220224dc0a50dde240429d871713aa1454382849a920327cc55185528c77173451980f10f7918d62a185410019186631a863b0c3123de2dc88668acf0b242b347bd8b72173c39747b58f7a1ed423248e78b72173c3e7871710cd22de2dc88548fbb16e442447bd90121ed618488808f6316e43f740c18182063400c40c1818206340a4479b929e0bdc0e885788177199c07889d502f602ea010c91b0c0a00823b8c3a1098218f42ba8941039e07440e4875d0d06253c210841b09320f6406a80468ecb0c1c15f81808ec3181446c40a9815218da169c5570c861a5c169864a8e9b0c1c1858c55101e00fc3f240c98192125a2bec63f0afa0bf239ec1c9029e2c3a399c46f12d2189c5c0827d13a91c7e2e381cd1561146628c80d28e2f046c61c47138e76068a387c53b0e76153a384c53b16f502c605884908c730b1406782e0829f18f4320814e897f31dc31c417d955605f2042c061010910ae2ab842a828b131449140e7897e1c7a045c0e7011504e609c808a827f04fc04540dd81ba022a070c0e10115037e06f808a81eb051404540ab8156022a00dc01b01e9052600d8148803300640a441078032041a378c3c509a212da373c4c3150d1b16432886110ba2114351c5f112d119a629a885c8c2b14d440045e38a6a1faa147c379051e0dd20b6c87907c21992021c16d13e2147c0738269008515263208ad4886b196432b816d0a9209c444384350bc614aa308c63d0c92122c2b845bf86ae28d4334428f851e2ed22ddc0eb0a42129a2cbc1b903f9094e03f80810c1104ae37486f10d92275444a806304a614dc242812a8b231d343fa447988f2206a1f9c3f317411616400847d0ffd05fe0bf885a8127024c04886188187030c045456382ce0cca275c4eb10b502fe1768337017e059402144799022254c40944658b72201222dc54f0f361532157c2af0cb110f607982e884ef0dd41bc828f04ed0b9630786110019058e26180d50622171c1728497116e19040b142e581aa0c44467856f018e0b940b08b1a885717cc21e8620873b16b422b85b0872f05641e040858c06171c04240e581ca022a182c2bf06090d0e124833685ff181c1a9866485b7158454d42b787520f8a144c27103b9099e6318876849b14d4427421786c20cc210ac3610019070e3fa830b1061023642f897710c1022e045808c811f0c545298464811b023c046800c8353192443c416382c2085a08fc80d0f221fda087c26704ed03ee0e48005119e0b740ae8a7c81e3198c1448666815b128c25384330c29010e5d283308067295c215401f8b6e212200bc5bf0c91005617082dd02ba0994035400d801a1ef2009c78b092500360068015002e004c019873d177a007c47086d9056d007e0068015002e004c019873d00861c5c5de86d9003e185c2f8810f172900360068ad7177a1ccc4c08b38808700340098017002a00cc39e85970f6a00dc5de403381f6005400b801300861d941ce800d15ae2ef43738033015a199c59c830903da2fe417f803d0c7e2434078837d17c902b600a801700261d845de839d001a2b5c08f891b0cc6181c00b801500261c3c019835910fe07b4184898f01f61bdc35680430eca1b9c05685850e2a058c3208abf08fe0bf41df80fd008a274410881c30b21058e1ce800d15ae005400b80130eca07b42c286e70066190c486837d072e124a056c7650dce00cc31e863f0ac6158417e8677015a0e5c24a411f81f6005400b801300861d941ce800d15ae2ef437380330cc21a8c59c830903da00f44c4863f0ac20bf433b80ad0a1e125207dc0fb177a003456b8017002a004c3878033167207b41ab835902021a6a07dcbbd002e0054009870f0066199433388ff0c0e2e62021c00d15ae2ef400b801500261c3c373803316720c240f68101008618fc15f82cb059226243da860716ea2bdc08f86770d360d6407d82fe823f005c00980151672010c1638717057e1ed40068ad703da2ef431f858513120eec38484cd08b62bcc480404380862982080c91b0c0a111c2c34043801a)) (q (ReplayFast.packedGroup 6 0x232c3d985e70f9e023c2ea8a02813701dc03c805700f6015402c865f0fb604e404e87b30f6e0d4419587d3040e08443d7809b01420c540478a53110a232c48185e70afe1f3c52283d7084a12e412d84a882731f0c260833c813b1edc1a8832b0fa6081c10287d7110a240c49d857f05ea1f0a04bc09704f20d2c3ed836100f601e403b805900aa015c32f832b0fa6232c3e782e50bae29d404e88ed0a6204e43eb427980ee01e402b807b00aa016432f87db06561f4c10887af0576131426487bf0f56036e18d8942812f01ec03c807700b2015402b80970cbe0d143ed832b0fa6232c3e784bd0f86199433385e70a6209e406d434580ee01e402b807b00aa016432f87db11961f3c04e87d713b229d4476853102732e1c3e340db91da1f1a04ec07b00f201dc02c805500ae29d42988aeb0cbe1f6c280850f1196199447087c70f861f3c2f382790fa5025e04e80db012e13143df40db933e027204bc7db00f601e403b805900aa015c04b87d712761f4c195865e812f015c02c807700f201ec02a82110f5e02743ed84c90f560c6c32f8b0b012e1f4a04fc13900e902763ed809d0142154c57585310a6a198427d87c709e604f4278809f04d610a204fc4f109e6050c1f7809f00f601e403b805900aa028402b86250fa624dc06d87d711761cba19ec09b0142098a165c7db157217c43e542078596081c3d942cb85961eac18587b6859708443d7803f0f7e0b2c5ba83d30f85084610883090f6d0cae2f88ab8842301dc03c805700f6015402c865f013e026c10881ed0f6d0ca629a824e864b0ea425142f58136028426083d684b71304265825a85c70ef432442cb897a13243e18b750f55098e1d083d884b71f0c07687aa843f2abc15241b590f2309c3ea41af8d52153a06dc409159a003205cca7901b6009c102833d0582236c5a1864d04c6108433f856b0d66190c0af80b9000a06bc195415f867a193406d8c57124a06bc26e80b981b62d0c131833d0c9a108410280270d261b3433f86b30582258419480b9026601fc0bd825a81b70b0419e82e30c9a057c01289a7036a1234059821f0622036a10fc33d0c9a2d0c21082050d4e2b6c33f41b5867a269c18882c116860ef42c9833d05c60cf4326815f16861084012820505822b6c587867f0d261acc35386cd0c560ca42838ad9067a19345a182c1091a033c321813302f6315c492821f0369096e5688c56843f01fc0994205867a0b0410280c505be081e18387b6840b0c943e1833d0c9a13ec25384ab072612e42668af083bf0e041c141a98af215cc1cf853d163a1f7412e894e8163216c43c85070fb61dbc3d380b0833b20c4184880a82271ce417640d988be1012053c143115101a623385330a99012e43b81a30ae615c40e08393035201a4230846f08ce213c06c804b103e2c1c05382e7062a0f9a053c3b9040d012e427839303821f6c3b787a7039e072440580a709120e6c0ef8495114219cc27586850096044c3fa804d03d1044e0d0825a814f202c42783930fb61e9c42d80a709ae133447284a913e2149c06282b5033a1fd40d08225062214dc089886d009608744ff419d843e01341dc849c814f029c43240d990ee11bc427839309f61444472885a80d3053443b80d909f6140c288886510b619142ce806881b31884313827d00ba15cc0e087db0ede1e9c2aa854d034206745c087f5010621fc36a82a5164a071c40f831705de03b406c8abf10b506a643b85730ae21f6c3b787a70352018420e8399082e2a843c585550c4e2e040bb827d07821a6c04186d5054a071c18982050cee20c416581cd81f20bf20d4c8770ae215cc0e081a30fb61dbc3d381a9039e07240e8880b0e3a253c347846f0d0e012c0e6885b111a1d7439a425b8622044a0f4c4d100220fb20e6c46f109e1dbc3ed868f0dda0e4c24483a506fa07a406281cd0fea087c26982b513e2128a10fc31b009a087c0f1891110d90736188876f0f4e044c0cf8745043a21b20d4c8770ae607042b881a3103e06a40e6837d040f0b9c18a8794839b20c424487db0ede1e9c1038303062a0c5c40587f5039a223c34782cb01f21bb417e83a5040a2572103c1c1106212243ed876f0f4e0bbc06280ed040e1fd434786ed074a11bc38e888f01f21b4a103c1c104a2096c0e689f10c46202c18a82f505de03bc2ce41a9903e15cc0e081a9039a081a0d4c57110b60e6c40f857303821f6c3b787a70d1e06a43218481111e081e337880a83531dbc3d3890d1061068e43b88790b8606a443b88790b861f6c3b787a70bda213c23785cb040e207c1a281a3179e2c94458871c8347170c4ae827d0aae15644d287410a26253c33f88990e462c7435c81cf0c1a031c0408b8103460512103c87910ee170c2f6884f12ba1ff443b88790b862f3c2b888b107260e545e087f5038213143ed87a705ce0bb41818315018a202c41882070da6044c07c81a1111d17b643b88790b8613343fe8571072626ec2514345868a1454328404f899a2f0447284a90f02013c04580750786185a0d4c2d503510c3e23385ed00c905a60b4808880d7073c187806b0c76097458e80488fbb05640ae81128f7b007420647b18a6a218230bc42d07c9115e51b8616881b16b42d884570819172e4b4887685470a8c2e5895c8f3321842f5885e8ec30f8443542678ea2) (ReplayFast.packedGroup 6 0x1344050803b007e0c5c05384b701ee0ba41738b3701d209a4138826d018216341b88379066e0d2c31482fb0b5a0b1c5a240a7862e0424298809780f602341a5866710ca216c25e80b0811b0dd4319837080f7068c33680968023004418b808d03c213440198155049e029c0f480d9001a057c5ba81930a6201ec159837106960a6c5d78ad30cce1c620c9c24f062e0ba459b8c1903fd03665ba854101b22cda053c4d1006602340f08155049e2dd4050803b007e0c5c084801d03560ed41f180a70486064c122424f8206150c25b419388ea11440c94245857a003412282b30c5e0de2121cb45016a1c62053c0a702be18d4006847513650556050803b007e04241dc8119014e05520f0c08d006600fc18b807303c219b413b41e981be010409041e180e6134418b801108ee0784053815f02aa18d41f184311859078623b801109a2028401d803f062e04240f0812103d20f8c108c3b9023107a603889b5084a10c427b41e188ee0044268810902320ee41f184250862195208cc05500721e5408c82c7110a27041a880b50302112c0028a6a823320e43c887fa816b015401c82c7110a27041a887c1167606042258a6b010602dc05a86cd0c8627dc196825714b9023601980a1007e0c5c0d381a5011a004408c81e107720f0c1e2800d05662d6c08e80df0f2a081c23b81e90866091431b8b1f1689081e03a81d905cd0786008811909a20c5c0f0847707d6081608e82e883c3069c5ba83170a5e0ba4268811d07d224f432a41cb89a212dc08a82e8823306940aa81cb0c6a003423a811883970c5c1af8295066208e4123824303960ba407a811d179505561e183c5001a0d7c14a8331048603d2046c1a500662dd418b866d00f626cc08c83c5011a13bc006411989a212dc008811907d5023601981a50142066c5ba8109078a003413a80550072068c1d981950ea2099c25e853b058e0d443b0894b1736247453c8ae5156501ee31a8531006619b45ba80a1062e13bc39381a280671344050803f062e023449b807b034a0ba408e8115002200cc37884b705ce00341dc84350b2e0dac1b782cd040900ce26884b3006501ee18b82e9126e0c5c074815505ce01ec32e81eb09e209c42ff407b862e1344173803f059a24dc03d889f0ca609b40ec837101be0d2c1e18893096e004408b83e9072631446044155926e191418b81550c6a07ac443889f09d20ab461b8370811b2dd40f0808d09a200fc18b82e9023a045410386f10b1a295a103c08d062e0ba408a82e7034a069c01f8b7509a202842a2800d096e0abc1dc83c306d60dbc2cb80df03760816198829d0bce10ba046c08d007e0c5c03d865303d611a2046c03f16ea0c5c32e82e905ce03a4295842d0862109c10381c1007e30d410283b90f2a093c29a808c840b1344102420789a20f14102c58d07c501ee03d8656821f0a3408741eb96ca16720f0c66b16ca0aba0d6c03901e227cc309418f892a1bfc4284179864e0cb40a9817882bf0d7c198828d06e1028618b80a1105e00fc3fc8b75104a22fc0af8b531059057e4128109097a06b441840a1862e028441382e916ea031441280db88fa2ec2050c03f014100ee268803a8143057c49b882c807700ec184803f062e2dd405080db104e063c49b83091062209425e8109105e22fc0d6c94b0c9a079417480c50932107c02a803904ca186c3a583cb105207ac24d873b072d063e18b882d02be19b4147415f862e0ba417380e903820b344bb882b0b3a221c449889f0273076406f40db80760c245ba8825097a0c5c27e847d0b51028601d830916ea209425e8317034e028441782e9018a036c41687830bba24dc32d882709f625ba06dc31700760c2417480c516ea209425e80db12e6209a06dc03b06120c5c17381c105d204744188011105224540f088d4814306940cd803b06122dd441281090e920284416803b06122dd43a489a4814300e402a84bd0a9e155421f84610e960f2c30d8465104e0044418853b129619345cd826508e21c1438389d5113609d40ae8b3909320f143e2409791f60dd203dc37904de09da01dc03f16ea1ffc25e803f16ea0c5c03d809710120ba41738b65018a07040ec803b113e24dc2ce880712ee201201dc03f0075025e03d8b75007e1ffc08488030aae025c40580210a1e00e402a880b1616201c3a1864d0c9209942da83bd048a063c0b887fb06821c5a04bc05500721ffc3a1809680f70c5c03d82e8812f1194400407b81be031401f8b750ffe0c5c17381c1059a0a2401d8893100a25dc403893710121ed44a5403b8ffe20042c2897080731e5c01c803b122101e616482aa80ef0924120813f026a100403a40598b122d6202bc47b0ea616b201ac51714c5008e02a8023006a19f202ac09703c6015c02c807700f201ec02a80a10e5e1f6c49487ca8143081c04b81e30f6e02843dd87730fb5028602b805900ee01e403d8055040e025c0f1865f172e179c0de82cb0fa61edc10887af01420d2c22082f9148e0afc3d9833702ca06b2050c097037a0cc204ec9f10cb9026e15d80da812f1f6c04b87bb00ee01e402b807b00aa016432f809b0f7e02743e187b706a20cac3e982c7040e2214481857b0c8611f425e8aeb0f8e143c49b87d6813b08443d787b706a20cac3e98589058e01542ab82bb1276190c3eb815f110a))) (q (q (ReplayFast.packedGroup 6 0x67e26b85e3131e1fb20a5cb3315de0154101814b0be20f9c4c786210a7e093423580e90c0602320a5caef108e11bc4b4853511da189c2fc814515260acc0cf836f04ba268419e405586222ccc0a58847100611bc0e780450c4e031c02a414b89ae263c4cb8614825f08fc110893b10ee207c3fa838d10ca052c09781a18b6a00ca097c86d109e24ec43b846f0ede197427d89f1134601a42aa8251048214dc0d082c910162a94019839f005e025c09742c984a221b443b876f17c6070406380330aae1d642e282c8871b24ec01985b5126108fe49d803a844324ec01d8788829724ec42784c5029613ec0cbc9630065052e427881f127621b4432803b0fea0c444208959098a1dbc4d180690a6e00cc17b802f0bea03a20a3c5f10cd1048643089c710ed00ee53984cf07e604840a589f10a4e147c0a3803b18222f9c27d820b106610ec4d141478482302c3b6840d080e115a090ca73099e0fcc0cb865d13e2149c28f81b10482051c070804106620dac1b38120828f133c1d483c3018600b40a38415119a0f920cbc4cf082220f442084cf047e20dc29a898f1071052e53983f30cb900ee32e831b047e14a44f8852703620ad401d84a101c2030c0a5800d0a8a301c125810d08a6045425b414b82061dec0cb8345096d030e1e38a0480770ad418d802d0076052c061838d0b6217242c581bd0441030e02080c2882308fc105831b009a0964443859d0a4e06c40a38411005a048c1d48040882303841e1849c84b303ac0c6423f8a3e16ec2ce41b18a4e27c428f823f0f79063618d8410830b155c4c1412b885604aa092c185031a0492095c5e903621d54550862302560962214c51500f110962fb8118871f1a1c08b4345871e0f1c61a422f822e234c0fa422d845e08b41a2441d8dee045a20bc3ed07f110565918544880b022c25343f38ca62cc444342738cba09cc4f843ed8dfa04621f5c0eb02dd0fa6198883687cf17c4557862287c7075c33743dd90320c1c41543db972e21b21ebc4e709c6091428180a087a7241447443c18272045a1ccc55710a50bee27084df13820bea0d4c11d011901e6074808c807300e403c405580aa00e40d4439780aa29a20b4c055007205a2035c055007201aa1c1c03900aa1dc21bec03900aa119205dc055007202ea1b7c0550e390d8e02a879a825700e402a812a869b00e402a8732868b015401c83f2867b00e402a86e28657015401c8716810b01540424163807201540b142f780aa0bda015c03900aa00aa07dc05501f50c9e01c845a853300e402a8298864300e402a8b1a85f7015420a401580aa0052017c055007200ba17ac0550d7d0b2e02a86f28593015425f42b380aa2262156c0551331012602a80488557015401c83da825f00e402a812e854301545a8429d80aa0c8209dc055007204ea147c055007224fa13cc05500720d3213bc039163900c601c8055006109be01c80550b3509b602a8b8a84cf01545bc425b807201544fe425780aa00e4548424f8072015452f424580721652121c03900aa223a11ec03900aa223211cc0390f41084601c8abe840f00e43ae420580aa29ba0ffc039091d05f602a803902f907f601c80550aed07a602a80391579078601c805515c5076602a80391505072e01c8055156506ae01c8744832700e4363415f80720154535400b8072002a0aac0390ce504e601c8676823b00e444a41198072015443f41178072015434d40e980aa00e44ea40d98072015434040c18072015434840838072015404140b180aa19fa053c0550d25018e02a806281430154347409780aa226a046c055129d021e02a80390b8101ee02a888280e32dac42c87870bca15d2025c0ff10d900ce43685570095006633189c7098e221441b4011862e0b9c0438073007e07740e0808716ea00cc008803f062e06ec00c8b5b096614c4268810900e201ec2c6809708ee1f4203dc3e907c6047423b807a80e30e4c21984250b622faa01dc1a50206048200cc31705d206ec01981ab003a021c038801116ea028401d803f062e04240538019066e023408c83b9039502362688109048604641dc84b7022e256c2c6808d0baa2fb2053c4d10212040c10b8211096d021e00884d1062e029c06c8087034a15141028a56810f036400884d1062e021c09080e905ce01d4136826903b20dc40f48197029204e42a2408781b202c400880a716ea134401f83170206151452b844f022e0f8c1778087062e0bbc008806f04da09a4060837102730cdc5fd40d9816200440538b7509a20c5c0e584b702060ba41738b3701d2045c0e0826904e209b406083e906e20cdc1c9893d06c630dc5f540b180661344050803b007e0c5c1dc83c3078a02c40d3807505d204e417340b1862e04240f481190162040c006835f06ea0dc4159866c816304840748206810f021c0ee40a7814e069c03a803f0b1a069400880a1007600fc18b8109057202c41b980d90a8a00340e5835f042103661e281cb05ce09c422e40b1857200ec5ba8011034a028401f8317021218b41b586290162072c298854508aa0b9c13485af13ae03641988b4481b30b1c4e084eb0c8502c631483b9078a0464006823d047207f414e40a78066134418b80a707860f141ee81e9024a049c08180e9001a01d415681d906e20de4150862d0cd9029e008803316ea) (ReplayFast.packedGroup 6 0x25ec02c4077931e0bfc50086ef00ee2452054c8450aae005c40a8837058200f4431893b10ca218448585f1099a02a411888e10cc62e5c0e4835106a60d5429c822e817f155c2f480988153005c169407d802e205441b82c110ca17ec2af86430b02270c17f8a010dde01de20e8322807b005c40a875b10ca28e43778adb065628cc4134039850a0cf200cc0a90b55005e3ad801910c601f4413885d002e218401c8b750fd601dc40081ed10ca28cc37785f1131e26242c3803d0c7e15f407c826e80ef005c430885d00320b3c4314039802e218442e801910c6209c0648850802f186c0c7831d10ba0064431807d054a209c00b885f05a21d6c4328a330dde0bb40748119022e07ec05f8b750fd601dc2f3860f05ca285c10a8333141604fc493837b1002055401c81ed039901de00b885f017e063c09a85d700ee22e407781dc80ef16ac2d6844d080e01dc045833306ca0ba20fdc86310a207ec4a581070c990bb61ab890e820f099436b8705068e017c0ae8159020d063e42e8827106e219451986ef031d03262e186970192193a0eec2ed05d20c540ee4135802e217c10a86a106620ccc123807714e204d4522418f90ba0064431875b07f9041e24c83a1035d00664138865002e217c36c886110ba17c400c898b1001006608380c5062a005c42f86d910c2219442e85f1104e0a943ad85570032010c1738851038227e42b988c50b6a211432e801109f61fac0c787090042099a083c31505d1005e0838863104e0b444328a33002e164c3ad82e312c22dac28a8261011a0a840188884820f041c4138361100221944c0885c86c319ac1e9410790c2209c2c988650f3228ec2a5834b14120fa205fc3f3069621743ad8865017e0924083886311c22184332871b11fe179c29d8a470b5a05342da864b06560984461410790ba02fc43283f3069624ec4308667122a14c41b0801d008600ec1dc84cd020e12da05fc85d07e60d2c4328837080a218c3338665127602fa202c75b0cce14ec29c83fd94f20fea1f9c85d0eb60fcc43188650dde1a8441b8add140229e419543f390ca2174413893b10c22a141f943fb95ba0caa1f9c6a1106d0fc61038643058a0c84197c32f092d0c96265893481cb0c9407243e7864a101210ec0f305d902663018ac70b6e1b042cf86230856087404c8688878f1f0425880f900f5027e15f8b3a80ef091c1208077001a0ff434c809e842b0d7c10a437385760c541b943a991ea101203ec07d10020c24413407d8752214425e864503f60b4c181807d0742211401f87eb0616209a1d8c1590aa901f62498499018a176c03e43a985a6209c18587eb071b03b4611436f8aae008419542d3902a0c1c41342c982ba0a82152c4bd099221445ba87ea8193170c30880c9102a0b4c42e40c984c20a9442285c30c221d6c16880110fd6130c28c8035011a0a8416386430ada032413b42a58b86184424484c10742284424940e58946129c1d680e500e90a2638781e5067906b638781ac84fb0e542b8419393e61534324864d0326106c13642738d5a03f2134c2bf15fd093603084631542171423684ff0c4e153413e8537054a08fe04186d484770fc428284de84430c6c50f41b19006270c40240178a26005a0d4c81901aa1fba0cfc01b0081054623c881882971aac2998537023203f457f41478a6a199c07886ef09c205ec19e412f815e0544098412190b207ec4f64105920e03a464240d1874a15d205dc6cb0231015606780d703510076539802f00aa194c44385d901de02ec25583b1003a023c14440bb81de0bb202ac02f008624ec498865d036227c402a826904760804068805107f602ec1d980bf003102ee3c4884f10ee1fd4019880b017611bc2b78ae681a30c5c3bf40bf828e1ec205dc84f10da1fd4405883103da274202ac02f0cba149c0478931008616b42f3801910da202c4c58830808729cc0cf80550cba27c412089d9017e0d9c02182e880ab29cc44385d914a603bc047836705da0b34198402f927629cc110823f025e04140cf805509f627c412880bb0ca60484422885d0fd61d6c06885f10e1200ba090c9cd06dd02ee3b3884b0fe221a43d8886102422a4c3848af5044a181c03c4055927604bc08282210296067c32e859d0b6a05343628b3300aa212c43487b11526246c5d188c307260e540e481d10956023405080c5023a091416280ba833f147c2ce813d0e59052e40d8ac1138e205449885b504990416097893b020a052c56089c71029052e49d823f025e0414110814b0ece212c3f888690f6220f443088ed0dde0c441128a9305822ddc0ec414b825e04140a5836f00aa16d432e84fb13990416097823f1276147c2ce865d029a16d40cf8105049a206a0cfc833107a1a8c41c410596660b04082884b0fe221a450086ef06220bfc5d18b7701d20e7c0464105820a0c443f386a30fd904164858ab714022d1c07486cf020a188c31385f108de211a082c105043d052e422885d102a20dc23785f11216198c470853b0a720d4c07489b90c4a1b3c10f40d18cba24c427d88450fd611bc5934055927604bc110824d047e067c1888055029605340688959110e167427d89f1056a0b24120827303820b8432086fe859313ec21d84228297052c18e82c886df272c42342c9938e17c407fc53501fd09364088ac112d1)) (q (ReplayFast.packedGroup 6 0x172036c831003631740c5830314b20aec262880d062201b409b882f0172208408a812502061d24051813d07d50496406831103160c0c52c82bb00363174262806d026e20bc08a81a70145045629a85010359028e00d8c5d03160c0c52c82bb101a01b409b882f098a0c4451c8b6f0e962b6c04b86b70e262b2c08a80a311f5045600d8c5d03160c0c52c82bb101a01b409b882f01722084262831114722dbc3a58adb012e1adc3898acb014620a44e183dd066209041238075021b0e5c05ec085059d028e3a5853b014501b600d8c5d06062964262880d0e9613ec081819b1596153c2aa853b08c2043403680bd105d04360c581a709f6296415d834b06d604342ee892d13bd043641789b10cc9040e00d8c5d0606296415d84c5101a1d2c1b88379069619ac41788ff0e1e02f656d8a3901470cac4144095820606940c4812507aa0662016c5f10b02190c4c7847f0902111c29d82a880370e6c455818b1852296402684d1105217c43868557003602541c98581077200b41f240958736062c38680950146209204ac829073622ac2ab874b101a12f40bb85751746144416c81c9081a0bda016c0bd0579006e1cd818b14b222ac00d88291852134402683c5012a0f944d6844f096e04540168c5b04ae05dc27d82ce812b0e6c0c5870d07260254051c03b052102560c5801b034e30a4414839b115617c404a807504a210e42ab83cb0e96316c1da8177040a0dec3858580812b0f1404a818b09a2296402684730f0a0f9462d893d0862095c1cb82ce80370e6c386843f03162964026830309a21e7c093801b014623944f8810d06960e9a051c0a3033d0e9e1cd88ab185211340c5401b8606062c52c804d09a2049c3cf839b0e1a10fc4558c29074e01d4086834b0036113601d8a3b07b9006e00d83b4874f0eb41d380a3008110fe0c58a5904b20e6c4558c29009a0c0c414870d11c624541ff83b909a2049c50e8017127a26b41f2439b94b2062c1818589009a0aec114880d08f60e6c04d804d0576162411481b9088220bc19880b910410e6e04d804d0576162411481b9088201b20bbc5570316134452c804d07961d2c40684bd0c06228422681770aaa118421f846d08a2035c16c802b00c615d430e86f907360efc489445189320e4c1f28a0d185105de25e818b0606066c0bb8127018a125423f8c2903ca0aa448a444d931e20c2225c13d002d10de2988406845708ac19840bb850202ea215c3ff085510ce079841c885f11c42a6442d8a6a064a1f7c3ef059d10ae1eb8074883b0cdc14a8168812302440b48216882b00c433244118ade10361038496872f0f541cb800c81a71444069440b859e309400b412d825a26f4618840685530efc0f7c6f50df205540f780d8843f157c2fe88d880bb087c154405b80ba016a038c59300e1000616180008813135c296414989ae052200bc4f7002d101e279801681eb03d400b44058a3a005a201c521002d0ffe292801687fb13b400b413d827a005a0a1c143002d0fce28f801687d30ffc00b43d78a46005a1eac543002d0f4e2048016872f150400b43658816005a042c403002d016e02d80848093234402441bf8c36319207dc009037d000600080fa813f0c1c04f40e38c8a038a155cb6f0555048626b812086ab0c741d9423b88fa08ea192c313064901560128054864300a419042f5804e0bd212cc4d304b10ade26682b686a70c543d1434789fa27b2169c52715f10b3e2788016855f13e400b42a589ea21d2137c0ef039908b618587ec83f707c450b89110892182a0e6c4a7095613344a441318262138a0a5c879029624ec43b414b8fea20c45ba8c29103e186c3fa8879063a1dbc24482bf039a13ec28f89f1002e094401d8873181216dc2ac8a9d072615cc01681c9018a0b7c3218485048a04740aa86db0dd2052c1a489a300be0e920e6c4cf0eee128c07583930b3a30220ddc53509fa261a00fc01f109506ae1eb84ff09c5063e2d0822d0b3d05a60dd88a4817702ec11940e593e203920afc1cf164a274c16e815d05ed04fe5b880a0816b23fc16380b5000a057a09dc63d165904d611a81788017002c34e40c98cba0cc412089f081530b1409c4017802e2172033c0670a720462043c53b04a6198a033c0870cc500f60d583970aa500be4d58178802f005c40a875b005e019c42884bd007a0d2c10a8865104e10e415f830705f207c40f988fb0a76099c3808b7703f900f601e886300ce21440178017102a02a4413886510c217c433188650be212f43ad853b0a72155c2c181f304ce0b2c08c40bf84ce190a054c66b055e158c32c4067807a218c033801d079624ec43088650be2005c40a88e10cc6060c29c8827057e0d5c08b86f70aae10dc2c040778b06161c2b083be80cf005c40a803d10c624ec43080bf10bd00be01e8863002e01dc1e580a910a200bc42f893b00ce2182054c077074213142ab8837002e20543ad88c503a2072405486830d0a081c10284928153155c46281cf074202a402383110dce25641c140a98aae23140e481d112820e8426283d907aa106c1dd813b00aa14441c1849680fb0e84262855708de23145d181cf03a207240b483d902c608145e140778152214403e885f108a155c41b803d10c6005c40a8865041629b417f8a010dde01dc23f80d910c21be433585d3077e) (ReplayFast.packedGroup 6 0x5a40d384fb07e60db442484590fdd069e32e85b5118e25e42988535034d05a6145882d10de206c3f8884b0eca247c04f816506960d4441e816909f60fcc0f2853502320894549809682d319742da879d072612ac065833280bb05a410181bf1436059429a805d151a0fcc18041bf862a050433783e313e2107404881dd0116294c32e81490b6a0e2c17081be82d30c54416816506960d4441e866f06620ccc0b4828d0f5906163f687e1030a1f8a1bcc12510350dc6416886f10d22604403436b90ae0d8e429817f11c1049640c81251019097e40b880d04be2b042c188e1131e060c14f43578742296c1b180cf04ed0d362728840868f1914067863905be09841a4432f90aa204c0c38bda860f21540bf8a3a860325e43b1853107dd0b864bc8a3b0a620d2c167826b0bfd00de01b8be1139e25da0aac155043909a60aa821d02e714dc0b9854e843b1aac08c80fd04d106ae12888c904ad04ee26c84dd09b609fc00081aa80ab015409d82e083af0d0c0eb821c85eb196432b85dd17e2059c20e42f389fa004e29a847d0e1e096c009849309be03c457a837f082d0bc6445847085b312f441242d78aae1bbc39e86430587084408c42c181f6071c46240138a1a004a15ec6b1025f11f40974287850e271a12bc257123e156439e82070c860b14190849705ae2f72097c495025e2ba2082c54d0e1e0412154c4fd097a0d1c217429f84ce300a12bc89d04ad0a4632c8b0108550a16331802780fa27e42ab853b0a72199401682f3050a0b0419e4025805200940138b5d0e8d0a2e4788746800719641ff800284e71b04344876284e30db440c4263858a0c841974259839e11f42ac8a8105860b1448f857504a20c8212bc91f0119094623e8509169108f62da85dd0ae615c40a6823c8073060c01c40bf907a1d9c4168769058e060405f424f823203a404b82f707462e8a0d9c1b303e902ee39e80ba847f11f41d18a98845307fc32141cd9096215c260886f0ab20732110c573118a007a0e6c1cd0c86007c46282d714b507362b981d10392073405d88491282215205dc979147617ac5c08183017507364448856831f208c416882b12a62092054c2c3015101fe03f85ef031d072e2818b2680f70afc16d8643090a0aa403d40c98cce0d2c0644007800e0e1412741bd8bfe19720d3c1a7080e0b3c26780cb0d7503d60428017013b03d40a182e480df128c1d6806f019602720dcc5990b61069e33d82ce813b0274589865c81cb129c037c0cb0b3a0d0c03780e4817702ec45e412d894e102c09684a280f701ec48841a58b1606f4111419f80a2162c114409d8bc202720b2c1650ccd066600b88b30669062e1f9859d027a112c22a821506650596476853107e6197420382cf18a216741b28165039906262d185a10c020fda0bacba7011503d609e8175148e03d20bbc07b022e09cc180417586ca16aa0b7c913142e0ee41dd811d01560d9443e839082b7021461a4137873a0904605821507fa0cd2075c5110a1a0d2405886dc81c3285c2c1858103e60a6203bcb830cc608e433240418bf2109200dcb8314661094331400580360c1c40f8817000a22ac56080eb13f1001600d8307103e205c00283dd051603ac47c400580360c1c40f80770c361d1c002804118b612f41c4881d0236143c4a580a50dde28cc2e780e9011a026e1a081068083006c183881f00ee062c3a380050212010449d881d022a046c05286ef146603a4070809b0bce2e5c075c2f10cc9038632488c30a2a09840e5409b8e8e173c046814d0682203c2d585d7010a01d203bc01b060e1d1c40f80770136205c56086070c0a24ec40e811b0c96193451985cf08510376325864d1466173c28a832a813701dc00d8307103e001404d881d0cba271c1f9409b80360c1c40f874703160424325864d0cca198c51984210a2a0d5c2a385cf0395010652c82bb0316131462e8589013621ec31881b90082038435a407781ba006c4558a59060e207c5c18203168e28cc08b80830dee1b5440b8ac10cca0444178807681bb316c00d8307000a0e2425a881c800b296400d8307103e062c06e8145103a1d1c18182bb026e31742da81090406131408a86490c962dbc4a584fb0a2a316c0ad8393072a03ac45c83dd16d6098417a80a1000a1a542b340eb81d612aa0adc5710af2157413082f4828b0aec2ee866b044104de0268589171a09c411440dd80360c1c39888ab01ba0f7400d8307103e28ec17889f9102d04962a5880e81bb049452c801b060e221c0d3825918b604dc0a283ff01ba203a0a2c81f00362b044424137903e049e12b881681bb04f41a1816f01ba0d9400b412586062964101801b060e1d1c084881f1156317409285b512d219d405184c508de28cc333834d00761a0c62d804704c5049662e801b060e1d1c52c881f115616d4101881d08de25a431385f9134a145428982b304ba192a081c3d3059d01b609e8406803701b44558c290036317440683110e96296410183030146040c41786670b862dbc56d8a390a760d3404640a38696028a081c01b18ba01b4455880d08de13146148311031629641018a3b122e0f74333853b0076316c1d083d90cca011c2fc838e814711bc262805d134605140cd815b02ea0dc414f86270c4a171c2e285f90079017629d85390cc218944dc8aaf047e)))) (q (q (q (ReplayFast.packedGroup 6 0xbdc03082130c4e29ec1e88048803f04dc4718137063a000c00d8187008600ea00dc4bd0a6a006a001c01f005a0dc4001802d14362d1c29a80571056208451d82730dfa078202bc003005a007c50d853b0a6a2d1c5c180d90e0609cc02e402d8006007c016882d100e20f4163835117f221a2016c01f0006015c410802d104a2d1c5008ab7022e1bdc08c87e309921fe43a588290be2155c47089f905822a8402d821101a60762016c01f000600b4032c3b30a6214d41f9806480af007c001806f14a219e446e83b30a7614e41b58057156e2a143b987c1058e0d4444280b50232200c0f380f9042208a200dc4fd14660af400d406f803e000c016816506a20ecc298843b0a6a019632e859d059e0d94137402d94a20644105874f101e20843fd87e5139e12c40638b47170603a401681188007007c00183710006007c02e8a3b0bd60d2c11588bc80bb0e2c4eb8c60804f20144bc85eb0ec61b042db8b470a6a25a43c740139056310c40640038026009c02e85350005017600f802700ca007c01388dd00ba209440687e30ff203544e985490c7e058c592405d80ba007c528806f0fc21f7c0e7814f030901be02e80130a7223745c1806f061a097a037c013003e14ec52888dd0fee0afc16b880280bb007c01387ff159e214c1cc8988804f004c29a806c8027007c013801300060174032c82d100e215c40d830d0fe1000e001814907fe0f5c03a824113b20cdc1b3843c80bb009c00f805d14a2209440687e30ff203540e780e713a6233c0638b5d0c7e18ec190405d803e009c528805d11ba263c5a3825f1006073c18287ec80bb2d8c46e88130ffe1fa414b82bf018e06045a3805d0035004e00f80270b260c7438d8667069601bc009806510ad01be19989d901e60772032ca5115de03c433388dd0026209440987ff0fd20a5c00d8359057e031c02ec0e9005b07fc0af402780da010c064801c803f009c00f802d0716318a016c01f004e017433c8307143614e429d85350716314402b888503c220ac37e8272803f009c02e807d003e20b442b87f1107a0d44185853910d2155c05f401f803e009c03e805d0cf214d41e5820311ba14ec29c806506c6015c55b811711a600b4542822c80cb14e429d88dd0cf20dac02b8ab7022e030446986b3005e00b641485f10aae2e5c0d9802c805f2a143b987c1058e0d44017405791ba20843f288390be222445cb805b04ce034c1274027804e0c5402e806f05d203cc199834b11da04da013c05d0516015c0328a1b06f214ec29c80e500ee286c29a838b13ae040c4428027013220a2072c30710ad019602b805d0cf20a2c18e8187020a14ec29c806500ef0014416886f10361fc42ac82bf01aa190c04f88cf0585019602e867900ae0c740c381050a72007c1e580e5025219d440c880d00ca09cc37e80768253017433c800500ae0c740c3810505160e2c01380bb8b6e247c05d4027804e219a082c28b000a0414416886f10361fc415f85bf01aa2d34258898d01ce198c130860103d1041614580050c8a25e441587ef10320afc2df8b4d131a039c13080eb064d039633c80130a6a13f44bc80f10476041202bc05d0cf200141458057032203942c9807d0a6214ec29c836b0206050c55b825f025e030455581290d66101c5f9813282870014145882d103621a404f82d6825f00141458191020614e429d8ab704be020c366812f004e2214414412f8cc205f419683390e7a08d2081c83d101e20e42f8802680fb0ecc02bc59300ba0c740c38013026d01061cb800d8206101c0a1800c802719e427e85350e1e004c09786630d62010200fc05d09aa015c00f831500de286c298853503760ffc1eb8075056a076c0cf406f85ce10cc174401f80ba015c00f818f07160dac63188851075007e02e806f00ae0a2c26a8051063a061c00f83ff07ae01d415a8c5106960cc423d81a4803f05440dd807d0a62007c0d487f1039a039c1c141a992f2268c0b187ee80fb01f41808559111101f642481a90ad1015e0df807d00ae0c5402e84d500a2162c0eb83ff07ae0d4c03a841907bd075e3dc81ba83ab20d44a08832837f039403ec057062a017402882e703ae0ba4079843506660da42c58441044d015e02e806f00fa0f5c1ff8075110e0ad40ea83b709f6014409b81bf044a02ac2c581910516001429d828d00ae20b4412880d10522adc16b4057910a1dcc2f381e300ae088a146c005107a203c25d8821106a20cc41c873d17060a62112c365068a0e420dfc35508461f9203ec05d00de04dc03e41bd901a1f8c41180d50ad101f614584d5037614c41aa804b107a203c41a807d106506ee167840707921f3209bc14907fe0f5c4438075048204da0a4c65d0b3a112c1e985a7042a0cc2037c06f030e02460bf88ec80df01bc3e487f103761f9a037c81b0376204202ec05d09721e240d3809106520fcc037812c812301743c481a701220fcc03781bc81230324072405d82920fcc048805d034e06f626684a70766032c21b41a785a6023a0a4c09101cb14d41d9409181ca0c5402181410cde0f8c17489f1037a1074048808b14a605241c5818b91e60b3a072c05d01ca0ca41f9806f899a01bc25340e581ca01b61f9818b00da1672072c05d019329cc26680e50ca614d4064405d803a01720b4c82d107a0d440b2405d80ba) (ReplayFast.packedGroup 6 0xe24093802f858a08f2016c0030cd600bc40f884f10b60a4c3fa886d0dce1b7c2ab848109f600b2017c02f0066061c42a885302fe232a019c9d711ba00cc408880d102e2aa438a8a3301c100ce4eb80030cd6195c2da823d0e2a06f2017c6d9000500b611e865a804f19ac148401f8856196200ec4bd04b1000e0018877003e20c4013880b0612007442d8c0510da00cc2ab81ed0b6a262432e861f09f608340e0856f02250076001801f005a000c418802710160c2443b801f0ede21b43ca855717fa07b44c488730be6007402183cb002221043fa82c712062d5416d83bf069e03e40f740278006007c013802d180a065c18a8779085500b61f9865d04320682013c01f062a000c013885b01b6031417440278006007c43b80270fea132401985b710e6069c00e40278632007e0018877103e20c4002802710e630242db802d003e3014019401f821221cc2db896d03920e4c48f8559057e1dbc3228489003e12e426284a90946052c06283f310820b7c54e833b10da01fc095401f891204241c98ac70b6e0afc3b7802f07e6128c47e84d3109e11bc1cf801f02c20ec2017c30f0b6e25b40e4891f0ab20afc54e8a81090a04ec134402d8006207c013887310ee16dc4b681c9158e0014418876f0fea1324016885b12a6312c12b87010fba0844514402d80061fd440f802710e621dc2db896d039230241c9891f158e20c415f876f091200b41f9865d095627d40658b9f080e005c22a840e805b132454e824d15021214122811d01421ba40e5846f0749009e0018877103e20c415f80050ede191401381090076216c602802d1016082c0e789d3153e0b7431c814f01ae0172016c003004e00ec602885b005a21dc40f8831057e00143b7813710822aac017884f009a2104555831b057e21dc3b784d110da00cc5bb88910b8a0bdc04b8047018a1a2c091803d033603dc27d89e90a9e08e42aa404791de233c208403d809a0c6c0848123031a03dc4da89e9080e0d3c298803c805f0e0c3218a6506ad00b60018877103e20c415f80050076216c602847d01b613f4067817300d204243b7821d059621b2013c0030fea132443b881f10620afc002876f004e216c01980d502c62caa013c0030fea009c26483f3032d009e00187f5103e001441887c910b6000c26482bf10ee1dbc00e83cb10da00cc2ab85b50cba13ec0b9806900f5007e23782bf12d2189c51a869f0565004e562822e8007000c0848013003e1d9c416883d06a2199c29d853902d2215c4348025858e155c17f86430e2a11fc0bb401f8026000c00f8011004a009c0c783071076152c5428866804f00940018013143614d402d40258006007c00880130212009c5ba83af168e00943a58821104a208c55b8a01074211bc08c80e907b21a0c023871f0412081453340258026007c001801116ea0ebc5a3802702120c245198b8301d21a0c0238025150a0d8c46f8846804f000c00f80110026042403283af168e009c3a58821104a208c55b8a01074211bc08c80e907b21a0c023871f040a022424c855502ae0bda013c011168e04240168a33170600bc08c81eb09f6009c3a78835106600de533897d038e0842017cb4714662e0c08c80e9022e1ac434188d3005e011c012c83511be20ca00fc013000600140c88025003e286c29a805b01ca12f409280370406012441588211556095a02dc3f3099e04b200fc013000a009400f805b104220344128aab156e28045a3873d03fa0ce40e889a680b7007c0018109002600140c880250c8a016c1058c2b17ee1fec40788971342053c31c8a650e020176321835700d5016e00980050322007c0168203009300945a38b83030203a408c81170dae1ac4469802f101e225c02d8834805b14d447689c1003605fa013c351016a221200fc03b0005004e0018013003e21bc2ac802700222c1c5ba884b0382231442b40278026007c4168003000a206c15f802710ae28cc0a14027903621bc01383f30cba16d401683930f3900b61f98a94804f14d415f85590ece04243318601153a190c2428a3302aa133c0e48230803f004c001801f00220c5c0218b07075e212c42b82e903820e84062851b1189007e0098003026e164c01d8857097a0bca009c01f00060424024801300220c5c5838b75075e0ba40e080c512ee212442a80611189004e18e8005004e0cbc016805d002500b625e800504e2006c0d5882a804f0014012831d0912009c03683f3060220ac40c8b47005901b6002827115de2b1c016882a8093007c001831b009200445838b75075e0ba40e08187018a25dc424822100c318f452d4049803e0c740018005004a0ca4024818700c220ac05d880c80c30c7401283290092061c02ec4bd004a2d1c5c18a3301d2036408c86d70e06016c139881880930c6c101810907e6059432e83010696028c4fa81991092134c13580ac803f000c00f804900ba0012024c01f063a000c02e802500922034030806d104a20a42f8828480c314d447680f100760b6441284fd051101765b28b07110e0b341988057873a0852024c003003e0c74084805700da00945a38b83146601240748119097a097c36b805b857e1cf410887010c860d1c0ff4049804a012202bc025063a0424577801b007601263ff8813005b2e0c32282bf0eca073c4e980e91342057436b834904ba)) (q (ReplayFast.packedGroup 6 0x1be4009831d067a0afc4c4864302220c8a009c0030002068c2ab8021014a0054244873100160f84331853b0182271c2c1866518021d44101803506a2004a005c0030346237456d8a3906de1d943864001802a002c00080230076237402180471062013651a81f307b5011e00185570c860ac451c8b6f00c61c0c05387290dca1b3405086ed011a02e424480470fb221cc3d48573140e0e041d281c9043e228a023c5570c86210430d85931062011c1a5821505f227a421c81f1016e182c5178138808f011c1ae82f903e2091402640478b261bdc2ab861b02e20204172860b0d42160450b8387077e091408e816f015622e41b284030895010e15f8830807702e42ab82b111ba0054244811b0042029451c836f0142029c03180b1011a14ec39d8a330d4a234c37b86cd0e06199c4e1823702f6010c01d882100aa2b1402381f5077a24445d18387077e0f34262855280ab120c28083f909c5011e333834b009900ee32089d30076086a021c8dd0aae0ac405c811b0042029451c836f0a7628cc333834b01421bdc46986430152010c0238203036624441dd8b1117460ef40268190808f199c1a58191008e013600e8332809310142ea80f4808f0ef459281b0808714040a3403b839e071446a80c707020472011c00b0002155c15888dd0c360054244881f02360084052803b0c82008c53c8515101e251c171864d02a6056401e801d068620340c081190182010c35e86eb158a080c0e9857507020e9424384c50156064c1b28531055d010e40686410fee047c0f682fd070e02dc243403d8a2a14d424184e313e615441fc84c505e100ee40f800111ba002c0118a790a2a203c17186ff004f00741998295042a0e5c1e982ae8047207c2ab82b106de28cc4064001801621b400a8489102e009c30d804315b61d7c5b78a39016202e404b8725011a1abc0118ac50df61b2431e82330002021c2dc87a516d6062413e829c80032b6c3af8b6f147202c405c80970e4a02343578023158a1b0c36880a10d4a1bb400081f70dc21aac320863d00ce0a3c32f835b05fa02dc07e84870992077c0f289090ae2042c38840238a6a271c5c884850a0203c4304844504a604c2000c6410c7a073c5768001041e2c944e989a104f6021c0118647043613240f24027902e1d7c30d80b916de28e456d8839012e023439280270076190c4eb855904ee0074043803d0a72197c021c09f105100f6331871b0bce02ac1b285b3055e091c1cb403b857e20a2013c53517221404043825a8017000c30d80150912207443588790aae008405280350c822ddc01d831d004e20bc0c080c101b2020c56287030d9a08cc01e8593003a002c5d18381090e02dc4f4834b06860cd4055824706ca0e5c157400b8006155c01080a50c82060406c872101822b1436e86a716ee1dac2e8805f04fe106c1a482df0166086c00584c9070e2e6c2a68913021619844f4403d800621e44388c27036a0e1c2d24027800602942ab80211426009c519882e8077000c43580350c822ddc0528557004220fc50080c101061acc366882f156a1dcc3e088cb11da07c409a40278906009a01ac00310d6155c01a8642805700ac017c3410a1500ae56e85570042046c19581d90ef9009e00185570ed6036408b87210152190c5bb824503920954461400f8006186c4388b09001e1d8c4bc8a3b0502110c209818307d9002620180408003073c13d82a7041a07e400480010aba292c06840158006009c0ca80270056001400a402b804e00bc002802a802b00bc25e8014805f000c40e8b53103500ae00188dd0ec221d443c886b172e19943ea86630aae180c0528183088e093c14f8aab0679009e00280271026216c00188590eae214c56d8a390dde0cac3b28824804f00ac25e803b002b2b6c01388eb005e0052013c63f0c82009a01dc0030ed621e443585570e7a029401d82d70c862ddc29d873b0e1e081c18f8511011900ee0018035857e20ba017c63d0aba156c01a8054805b0ef44a5402b800620744a58003103a143c40f84bd03ca19342e7870f0e8e186c40b80a5065603a404d40278e7a190c56d8ad904c5007609e88b90139005639e8adb15b231c41f8808c800700ac00a8033000600bc36c80270c360074418885b069a21ca00ec02d0a6a23b44e08a3f02fe1d3c00e40338cf200441d7402f8db219ac17a402d90560b64412853509fa11f44e38a650e1e1804018870505510056001893b00060054013401f8a721804331401d8a6a198c30080f111da13f423e80db05122ba426f870f0ace02bc1fa83c0802b000c30d8005003e191400e8593002a12f416c875710261ffc1cc8853057e2c9414b81ed130a274c4d0841f0aca05741564015800a000c00e8593003e186c32288dd002a20c440f880b10b621b415f8251047e265c5bb82ac802b007c00288dd000600742c9861b0c8a14d4179820b102620941cc82970ae615d415f878b0029007600f803310e6207c405801d10b500ae49d8002803f000c1b080031276000c00f81450711007e00186450cf200b436c89d7007a16d42ee814d003e21cc3b7881f10b61fd4436831101aa00ac0178ba3123e0b7c2458a6d01d5007e001802d0db200f42ef866b0076007a01ec2bb0b1219ac02c86190cb6024c14d816a8077000c36c8033850e000c23e89d70c86) (ReplayFast.packedGroup 6 0x2018c141000100960668000803702a4136401781de000200ac2e90001004618a8000801f00040078005002e00940118b75008600ec18e801b00a9003e0008005002e00c4012802316ea010c01d801300ba0c5c02c84bd09de004402a800f168e00545198b830082046427d8036804b000400b803116ea0044019803f0096237428780248097212c62089a4807f02a4002831d0eae1ffc421807b10ae0a8c2e18b6f0a2a0a8432540318062005c0008023007e005401d805d04060c5c08480a3009500c6000800516ea00fc00b83af0126061c287894b0e1e193403785c3005702a428781e5000a0c74434810705da03a2012c64d0c920994002831d0b9a0e84041401780022dd418b80170056004c021805f01020094000801500860264005805b00e222740e082ef018a296c24c847f09021444121402b80022dd4084805f004a001418e802b001600c4464875680630df4050402b81520ef417180e3166631040b08c3d0ab20ac445882a0804b00045ba83ae803f02a446e8005063a0ef417189d70c9609fc0b08062802f00040028b75062e042401f8187075e005c02e802300aa005404080991466009c02d801f0f3a227403885bd0062070404682ef0a221ce200bc005030e0ebc01680790017009c002c025002e2944029800b00ee009400b805f075e00ac002806b0156024a02fc0110001014e0128b35002d00960058017004a01bc18580888097021c01a402f8a6a013404e402580160424049809b00de0d4433388ed0a7214ec05b806d11ba0094035402b80260c2402a401980260c4c023400b8032005c005804706160152005c0190046002c01a801700aa017c18480130212008c02e86ef11da199c29d80b7004a010a00cc01700c200ac5288109033a0454000802b002e2944008806111ba163c181802f0212012c53c807f00fa14c429c8097014e179c0568b65010a01d445c82b9003100be0008053099e2d7c5e08b65012a13ec202859900ea0b8c172877480570004030804b002e01a4084801100562374017837d013e024403f4069838629e450080af061620a43a58068815f280453c87ed0e7e01a637783fa805700040308011021200ac0258a7900fe01f429c80970002012c030802b0212004453c807f00fa14c400b8303174e000405782cf17a601a445c8b3c815f00041b280ae80ff02a446e886d00fe20c4149885b0aae0ac438a849918e204fa057c0df184502b615782cf02ce291203ec1ad138201f2015c04b002e0c0c01580ae814f199429c82aa80570004529808f117200aa052c7570143013442d409f871a000204bc3bd14f20b8c325807f0a1e30f4289833f14021d5c04b40618002005c0308a5100220a0a030c001006612e400b806116ea1e22030c001060616240478477075a0adc0ba84a8809702a430d801710721d3c420804b18aa2084185874d0fca155c37782ed022a037405b8a33106a01840ea80e9020d012e0258896812f02340ec8414810702a432682c90931019e2e1806680f323241be406385620a82026c0a90161012e00084c916ea1f92015c001080a021420585c905d5005e00b802a807b02a425282c90921005e00080170066005c01e886d10b6024c3b788411062155c338861b14f22dbc16382b100c6023402686430e5607ec103403d802e00f441c882910a62b742878a7914662dbc0f282c7017100f600b855711ae0ac404f80a9013620e441a8061112e186c052894b0dde1934083870f01d1005e015801711ba00f4025886d1062202c3ca8557058e2dbc53c8ae11312229c04b844904f1012e46e8add015620a40258b6f14f228041638b3b0a7201e201ec00111ba026c41c882110821fec30d82ed15c22dbc51986ef065603a428a87050c9a05640ae8b750fca132419281ae8057017401a800b0046015402f8557058e0bb4476866511fe232c50087730f82020c06080b5078e1b3435981df02f22b442ba4017807a005c46e88db067e0d04015886d1062024c2ab82c70c362dbc5c8804d0c86028405382450e5207ea015c02b01fd005e0008315015e023c0398405010a02cc05e8017049612b405640af91ba275c05740b99676197a05bc00101da2f24201840506a500f6054809b10721d3c41088410c36155c5b782b1004228cc195814d0a2a1934171894702b2054c45c80b70a6a00f417d40b780020c54173808f010a1722059c405021902c6280842c815f00045c9886710e60ac404f40ab95ba027a054c2d10001001648e875680030014000409f94f228041b740399196270c01c8928806300c434680e88007000c204409d80060a9204dc0030ea1026600181208127000c0d14071800601c2044c0030b21021e001816c8103000c2f2407f80060b5203ec003117d01ee00188b480ef000c457406f80061c32036c003032901ae00181b680d3000c22f40678006303a032c003184d01860018bba80bf000c55a405d80061daa02dc00310e10166001866c80ab000c417404780061fca021c00310b100ee0018874806b000c4354023800621e200ac0031099004e00188088017000c41f4001800600040d18731001621ac4348b6f01722b6c51c89a5141e2d1c3a884fb0602219c02082750cbe1d94414400b800600040d180a50aae0084398800b07c221d433186650faa14ec07480d90d9e))) (q (q (ReplayFast.packedGroup 4 0x9401686490c9a16d42e6801b029a00ec2668003002d00ee0078a51000a0c7432485cd0036056402685550f2a1fd442783cf0fb900b60028501004d009600280270012237418e84b9002e13ec324864d0b6a00942e6814d0035009600780050f12000e0018073084e10c45a0803e802f001425184a7002e22e40128a470492085c172402580c2014c03a82410371007628380250c9100260028009030e00b40028009030e00745b48031800a00a44df804080530d7c511401d800a00240c3800f003a19e4012c47d0a0e001418e864d09260994014841f007900760028009030e003c0138737011201bc03389a50986019c384802b0c99002600e89d7001226dc01d401d8012192427d804b0066007401b8061093e10042578390800300cc2ea80008013170c004401d8062013a004c009004a1cdc3b3800f003a1fc2012c3bd0b6a000200ec4c90099003629f83590ccd00060028025001e004415d804b0066013c0008acd075610041c8820101860f0c10a805100be1e341134009877a16d400280090022012c0198031009e1014000815b146e00341d58a40801300140128049003a01d414a8008800305d400040618752000202fc3730001014e1f38000809f0774000404b87c6000201fc04f000100ee3378000806f022c0004033811e) (ReplayFast.packedGroup 3 0x21c1a583310666282c1bb83750022043a000c007000600040118065138d001e00180010046019401a800700262e5c0f68054800f000c000802300ca00440258033002a101401b83e9031500060018001002600d4002805503da003c00c800b0046186c023805d063a0bb44888101001a045c07486f70d9e1e4c022853511da03ec1df8245000d000e00f800311ba002400b802f01250026001800900da0014014804109f6193400786490e6e0224261870900de26940154017801e13240444009800a00a401880b3008216d4201807513b2090402b4003800a000c013800f0cf2007405240038012001446e831d004e)) (q (ReplayFast.packedGroup 1 0x1418e8021172e270c46580390a760a7a003c003000d002630d85930006008c00780470002010c26182f3001500060018001000f00d4002800f00b2) (ReplayFast.packedGroup 0 0x6008c01a80070012016c03280030aae008c000804300ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2420996 : (runProg 6 (evenMask 217) (s2420996,get4 s2420996 0) p2420996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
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
  have good : Claims4 f s2420996 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4039,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z950 u91 91) u115 115),Z1884,Z2820⟩,⟨(R u7 Z296 7),(R u7 Z1124 7),(R u57 Z2074 57),Z3328⟩,⟨(R u107 Z504 107),(R (R Z1348 u59 59) u155 155),(R u48 Z2332 48),Z3668⟩,⟨(R u7 Z704 7),(R u1 Z1649 1),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨Z35,(R Z4063 u91 91),Z35,Z35⟩,Z999,(R u6 Z1925 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1170,Z2161,Z3390⟩,⟨Z576,Z1433,Z2362,Z3817⟩,⟨(R u48 Z752 48),(R u50 Z1707 50),(R (R Z2722 u61 61) u181 181),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4089 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,(R u7 Z1968 7),(R u57 Z2928 57)⟩,⟨(R u65 Z405 65),(R u57 Z1223 57),(R u60 Z2237 60),Z3495⟩,⟨Z619,Z1491,(R u107 Z2419 107),Z3904⟩,⟨Z845,(R Z1772 u43 43),Z2762,Z3992⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4136,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),Z2011,Z3231⟩,⟨Z451,(R (R Z1293 u58 58) u154 154),(R (R Z2299 u61 61) u173 173),Z3608⟩,⟨(R u6 Z653 6),(R u96 Z1563 96),(R u57 Z2502 57),(R Z3928 u115 115)⟩,⟨(R Z896 u114 114),Z1839,(R Z2802 u114 114),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4046,(R u1 Z17 1),(R u1 Z17 1)⟩,Z965,Z1892,Z2829⟩,⟨(R u71 Z303 71),(R u7 Z1130 7),Z2117,Z3359⟩,⟨Z527,(R u60 Z1384 60),Z2336,Z3696⟩,⟨(R u71 Z720 71),(R u1 Z1659 1),Z2692,Z3952⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4071 u91 91) u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1003,(R u70 Z1941 70),Z2890⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1189 u32 32),(R (R Z2167 u105 105) u122 122),Z3422⟩,⟨Z580,(R (R Z1451 u61 61) u157 157),Z2374,Z3824⟩,⟨(R Z787 u112 112),Z1721,Z2742,(R Z3978 u127 127)⟩⟩,⟨⟨⟨Z163,Z4108,Z163,Z163⟩,Z1048,(R u7 Z1977 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z425,(R u57 Z1231 57),(R u60 (R u48 Z2242 48) 60),Z3517⟩,⟨(R Z628 u69 69),(R Z1505 u32 32),(R u48 Z2437 48),Z3908⟩,⟨(R u50 Z854 50),(R Z1795 u115 115),Z2767,Z3998⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4154 u115 115),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u48 Z2022 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z459,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2304,Z3632⟩,⟨(R u70 Z670 70),(R u96 Z1622 96),(R u50 Z2547 50),Z3932⟩,⟨Z902,Z1849,Z2807,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z976 u52 52) u148 148),(R Z1902 u69 69),Z2836⟩,⟨(R u71 Z311 71),(R u71 Z1146 71),Z2130,Z3376⟩,⟨(R Z552 u140 140),(R u60 Z1391 60),(R u48 Z2342 48),Z3703⟩,⟨(R u71 Z727 71),(R (R Z1687 u105 105) u113 113),(R (R Z2699 u114 114) u124 124),Z3958⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4076 u91 91) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1022,(R u70 Z1949 70),Z2902⟩,⟨(R u1 Z376 1),Z1196,(R u123 (R u107 Z2206 107) 123),Z3443⟩,⟨(R Z601 u5 5),(R (R (R Z1476 u89 89) u94 94) u125 125),Z2382,Z3868⟩,⟨(R u1 Z804 1),(R Z1742 u114 114),(R (R Z2751 u113 113) u125 125),Z3982⟩⟩,⟨⟨⟨Z189,Z4114,Z189,Z189⟩,Z1057,(R u71 Z1994 71),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z433,Z1269,(R u107 Z2258 107),Z3546⟩,⟨(R u6 Z638 6),Z1547,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3912⟩,⟨(R u50 Z863 50),Z1812,Z2777,Z4006⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4160,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z2034,Z3318⟩,⟨Z468,Z1327,(R (R Z2323 u105 105) u125 125),Z3641⟩,⟨Z686,(R u96 (R Z1634 u94 94) 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z3938 u127 127)⟩,⟨Z913,Z1860,Z2811,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,(R u6 Z1920 6),(R (R Z2858 u115 115) u127 127)⟩,⟨Z315,(R u71 Z1153 71),(R (R Z2143 u58 58) u170 170),Z3384⟩,⟨Z558,Z1415,Z2348,Z3810⟩,⟨Z735,(R u50 Z1699 50),Z2707,(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4084 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1958,Z2909⟩,⟨(R u1 Z386 1),(R u96 Z1204 96),Z2223,Z3472⟩,⟨Z612,Z1486,(R u48 Z2390 48),Z3900⟩,⟨(R u65 Z821 65),Z1746,(R u50 Z2758 50),(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4121,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1067 6),(R u71 Z2002 71),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z442,Z1283,Z2277,Z3599⟩,⟨(R u6 Z647 6),Z1553,(R u57 (R u50 Z2493 50) 57),Z3918⟩,⟨Z876,(R (R Z1825 u52 52) u164 164),Z2787,Z4012⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4167 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R Z2059 u112 112),Z3322⟩,⟨Z477,(R (R Z1344 u59 59) u155 155),(R (R Z2328 u105 105) u125 125),Z3651⟩,⟨(R u7 Z697 7),(R u96 (R Z1639 u94 94) 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3944⟩,⟨Z924,(R Z1875 u5 5),Z2815,(R Z4033 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4042 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,Z951,Z1886,Z2821⟩,⟨(R u7 (R Z298 u5 5) 7),(R u7 Z1126 7),(R u57 Z2081 57),Z3351⟩,⟨(R u107 Z507 107),Z1375,(R u48 Z2333 48),Z3670⟩,⟨(R u7 Z706 7),(R u1 Z1650 1),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4065 u91 91),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1000,(R u70 Z1935 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1176,(R (R Z2164 u105 105) u122 122),Z3413⟩,⟨Z577,Z1439,Z2363,Z3818⟩,⟨(R Z760 u32 32),(R u50 Z1710 50),(R (R Z2725 u61 61) u181 181),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4102,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R u7 Z1973 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z417 u89 89) u105 105),(R u57 Z1225 57),(R u60 Z2239 60),Z3500⟩,⟨Z622,Z1499,(R u107 Z2421 107),Z3905⟩,⟨Z846,(R u107 Z1774 107),(R u50 Z2764 50),Z3993⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4138,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1076 6),(R u48 Z2013 48),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z453,(R (R Z1294 u58 58) u154 154),(R (R Z2300 u61 61) u173 173),Z3610⟩,⟨(R u70 Z661 70),(R (R Z1586 u91 91) u127 127),(R u57 Z2503 57),Z3929⟩,⟨Z898,Z1846,Z2803,(R Z4017 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4047 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z972 u148 148),Z1895,Z2830⟩,⟨(R u71 Z308 71),(R Z1132 u151 151),Z2122,Z3372⟩,⟨Z528,(R u60 Z1385 60),Z2339,Z3697⟩,⟨(R u71 Z721 71),(R u65 Z1670 65),(R (R (R Z2694 u114 114) u115 115) u124 124),Z3955⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4072 u91 91),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1004,(R u70 Z1944 70),Z2892⟩,⟨Z368,Z1190,(R (R Z2168 u105 105) u122 122),Z3424⟩,⟨Z590,(R (R Z1453 u61 61) u157 157),(R Z2377 u112 112),Z3825⟩,⟨Z792,Z1724,(R (R Z2747 u113 113) u125 125),Z3979⟩⟩,⟨⟨⟨Z164,Z4109,Z164,Z164⟩,(R Z1051 u69 69),(R u7 Z1978 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z427,(R u57 Z1232 57),(R u60 Z2243 60),Z3519⟩,⟨(R Z630 u69 69),Z1534,(R u48 Z2450 48),(R Z3909 u91 91)⟩,⟨Z856,Z1799,Z2768,(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4156 u115 115),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),Z2023,(R u96 Z3305 96)⟩,⟨Z460,(R (R Z1319 u89 89) u122 122),Z2306,Z3633⟩,⟨(R u70 Z674 70),(R u96 Z1623 96),(R u50 Z2548 50),Z3935⟩,⟨Z905,Z1850,Z2808,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z977 u52 52) u148 148),(R u6 Z1912 6),(R (R Z2853 u115 115) u127 127)⟩,⟨(R u71 Z312 71),(R u71 Z1148 71),(R (R Z2138 u58 58) u170 170),Z3378⟩,⟨(R Z553 u140 140),(R u60 Z1395 60),(R u48 Z2343 48),Z3706⟩,⟨(R u71 Z729 71),Z1693,Z2700,Z3961⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R Z1025 u5 5),(R u70 Z1950 70),Z2903⟩,⟨(R u1 Z377 1),(R u96 Z1198 96),(R u123 (R u107 Z2213 107) 123),Z3446⟩,⟨(R Z602 u5 5),(R (R (R Z1477 u89 89) u94 94) u125 125),(R u48 Z2384 48),Z3896⟩,⟨(R u1 Z806 1),(R Z1743 u114 114),(R (R Z2752 u113 113) u125 125),Z3983⟩⟩,⟨⟨⟨Z190,(R Z4117 u115 115),Z190,Z190⟩,(R u6 Z1060 6),(R u71 Z1997 71),Z3198⟩,⟨Z434,Z1274,Z2264,Z3547⟩,⟨(R u6 Z641 6),Z1549,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3915⟩,⟨Z866,(R (R Z1820 u52 52) u164 164),Z2781,Z4007⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4161 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1105 u94 94),Z2038,Z3319⟩,⟨Z469,Z1333,(R (R Z2325 u105 105) u125 125),Z3642⟩,⟨(R u7 Z691 7),(R u96 (R Z1635 u94 94) 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3940⟩,⟨Z916,Z1866,Z2812,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4059,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R u6 Z1921 6),Z2859⟩,⟨(R u7 (R u6 Z316 6) 7),(R u71 Z1156 71),Z2154,Z3385⟩,⟨Z560,(R u96 Z1418 96),Z2354,Z3811⟩,⟨Z739,(R u50 Z1701 50),Z2712,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4085,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,(R u7 Z1962 7),Z2911⟩,⟨(R Z391 u137 137),(R u96 Z1207 96),(R u48 Z2234 48),Z3488⟩,⟨Z613,Z1487,(R u48 Z2392 48),Z3901⟩,⟨(R u65 Z824 65),Z1749,(R u50 Z2759 50),Z3987⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4122 u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1069 6),(R u71 Z2003 71),(R (R Z3208 u94 94) u125 125)⟩,⟨Z443,Z1286,Z2281,Z3601⟩,⟨(R u6 Z648 6),(R Z1555 u32 32),(R u57 (R u50 Z2496 50) 57),Z3921⟩,⟨Z882,Z1828,Z2788,(R Z4013 u127 127)⟩⟩,⟨⟨(R u7 Z287 7),(R u7 Z1118 7),(R Z2061 u112 112),Z3323⟩,⟨Z480,(R (R Z1345 u59 59) u155 155),Z2329,Z3661⟩,⟨(R u7 Z700 7),Z1640,Z2607,Z3945⟩,⟨Z925,Z1880,Z2817,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4043,(R u1 Z15 1),(R u1 Z15 1)⟩,Z952,Z1889,Z2823⟩,⟨(R u71 Z301 71),(R u7 Z1127 7),(R u57 Z2083 57),Z3352⟩,⟨(R u107 Z513 107),Z1378,Z2334,Z3689⟩,⟨(R u71 Z714 71),(R u1 Z1653 1),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4066 u91 91),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1001,(R u70 Z1938 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z343 70) 71),(R Z1184 u32 32),(R Z2165 u105 105),Z3415⟩,⟨Z578,Z1440,Z2365,Z3820⟩,⟨(R u96 Z771 96),Z1715,(R (R Z2726 u61 61) u181 181),Z3976⟩⟩,⟨⟨⟨Z161,Z4104,Z161,Z161⟩,Z1043,(R u7 Z1974 7),Z3158⟩,⟨Z421,(R u57 Z1226 57),(R u60 (R u48 Z2240 48) 60),Z3501⟩,⟨Z625,Z1500,(R (R Z2432 u112 112) u127 127),Z3906⟩,⟨Z847,(R u107 Z1777 107),(R u50 Z2765 50),Z3994⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4139 u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1077 6),(R u48 Z2016 48),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z454,(R (R Z1295 u58 58) u154 154),(R (R Z2301 u61 61) u173 173),Z3611⟩,⟨(R u70 Z664 70),(R u96 Z1618 96),(R u57 Z2505 57),Z3930⟩,⟨Z899,Z1847,(R Z2805 u114 114),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z973 u52 52) u148 148),(R Z1900 u69 69),Z2832⟩,⟨(R u71 Z309 71),(R u71 Z1139 71),Z2124,Z3373⟩,⟨Z538,Z1389,(R u48 Z2340 48),Z3699⟩,⟨(R u71 Z723 71),(R u65 Z1673 65),(R (R (R Z2695 u114 114) u115 115) u124 124),Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4073 u91 91),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1013,(R u70 Z1946 70),Z2896⟩,⟨(R u1 Z370 1),(R u96 Z1191 96),(R u123 (R u107 Z2202 107) 123),Z3425⟩,⟨Z596,(R (R Z1454 u61 61) u157 157),(R Z2379 u112 112),Z3854⟩,⟨(R u1 Z795 1),Z1730,(R (R Z2748 u113 113) u125 125),Z3980⟩⟩,⟨⟨⟨Z187,Z4111,Z187,Z187⟩,(R Z1053 u69 69),(R u71 Z1988 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z428,(R u57 Z1234 57),(R u107 Z2251 107),Z3524⟩,⟨Z633,Z1545,(R (R (R u48 Z2456 48) u64 64) u176 176),(R Z3910 u91 91)⟩,⟨(R u50 Z858 50),Z1800,(R u50 Z2770 50),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z4157 u115 115) u127 127),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),(R u48 Z2025 48),(R (R (R Z3311 u112 112) u124 124) u127 127)⟩,⟨Z463,(R (R (R Z1320 u89 89) u94 94) u122 122),Z2311,Z3635⟩,⟨(R u70 Z677 70),(R u96 Z1631 96),(R u50 Z2551 50),Z3936⟩,⟨Z907,Z1851,Z2809,(R Z4026 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,(R u6 Z1915 6),(R (R Z2854 u115 115) u127 127)⟩,⟨(R u71 Z313 71),(R u71 Z1150 71),(R (R Z2140 u58 58) u170 170),Z3380⟩,⟨Z554,(R u96 Z1412 96),(R u48 Z2345 48),Z3742⟩,⟨(R u71 Z730 71),(R u50 Z1696 50),Z2703,Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1027 u5 5),(R u70 Z1951 70),Z2907⟩,⟨(R u1 Z379 1),(R u96 Z1200 96),(R u107 Z2214 107),Z3469⟩,⟨Z609,(R (R Z1478 u94 94) u125 125),(R u48 Z2385 48),Z3897⟩,⟨(R u1 Z811 1),(R Z1744 u114 114),Z2753,Z3984⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4118,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1063 6),(R u71 Z1999 71),(R (R Z3205 u122 122) u125 125)⟩,⟨Z437,Z1275,(R (R Z2275 u112 112) u124 124),Z3550⟩,⟨(R u6 Z642 6),Z1550,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3916⟩,⟨Z872,(R (R Z1823 u52 52) u164 164),Z2782,Z4008⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4163,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,Z2043,Z3320⟩,⟨Z472,Z1336,(R Z2326 u125 125),Z3644⟩,⟨(R u7 Z694 7),(R u96 (R Z1636 u94 94) 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3941⟩,⟨Z919,Z1869,Z2813,(R Z4031 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4061,(R u65 Z33 65),(R u65 Z33 65)⟩,Z993,(R u6 Z1923 6),Z2862⟩,⟨(R u7 (R u6 Z317 6) 7),Z1158,Z2156,Z3386⟩,⟨Z564,Z1428,Z2360,Z3813⟩,⟨(R u48 Z743 48),Z1704,Z2713,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨(R u65 Z396 65),Z1212,(R u60 (R u48 Z2235 48) 60),Z3489⟩,⟨Z616,Z1488,Z2396,Z3902⟩,⟨(R u65 Z830 65),Z1752,(R u50 Z2760 50),Z3988⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4134 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1071 6),(R u71 Z2004 71),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z448,(R (R Z1291 u58 58) u154 154),Z2283,Z3602⟩,⟨(R u6 Z650 6),(R Z1558 u32 32),(R u57 (R u50 Z2497 50) 57),Z3922⟩,⟨(R Z894 u114 114),Z1835,Z2793,(R Z4014 u127 127)⟩⟩,⟨⟨(R u7 Z294 7),(R u7 Z1120 7),(R u57 Z2070 57),Z3326⟩,⟨(R Z496 u43 43),(R (R Z1346 u59 59) u155 155),(R u48 Z2330 48),Z3663⟩,⟨(R u7 Z701 7),(R u1 Z1644 1),Z2610,Z3946⟩,⟨(R (R Z948 u91 91) u115 115),Z1881,Z2818,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4044,(R u1 Z16 1),(R u1 Z16 1)⟩,Z963,Z1890,Z2824⟩,⟨(R u71 Z302 71),(R u7 Z1129 7),(R Z2086 u43 43),Z3353⟩,⟨(R Z521 u91 91),(R u60 Z1379 60),Z2335,Z3690⟩,⟨(R u71 Z717 71),(R u1 Z1655 1),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4068 u91 91),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1002,(R u70 Z1940 70),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1187 u32 32),(R (R Z2166 u105 105) u122 122),Z3417⟩,⟨Z579,(R (R Z1450 u61 61) u157 157),Z2372,Z3823⟩,⟨(R u96 Z777 96),Z1720,Z2736,(R Z3977 u127 127)⟩⟩,⟨⟨⟨Z162,(R Z4107 u115 115),Z162,Z162⟩,Z1045,(R u7 Z1976 7),Z3178⟩,⟨Z424,(R u57 Z1229 57),(R u48 Z2241 48),Z3505⟩,⟨(R Z627 u69 69),(R Z1502 u32 32),(R u48 Z2436 48),Z3907⟩,⟨(R u50 Z849 50),(R u107 Z1783 107),(R u50 Z2766 50),Z3997⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4153 u115 115),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),(R u48 Z2019 48),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z457,(R (R (R Z1317 u89 89) u94 94) u122 122),(R (R Z2302 u61 61) u173 173),Z3613⟩,⟨(R u70 Z668 70),(R u96 Z1620 96),(R u57 Z2506 57),Z3931⟩,⟨Z900,Z1848,Z2806,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4049,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u52 52) u148 148),(R Z1901 u69 69),Z2835⟩,⟨(R u71 Z310 71),(R u71 Z1144 71),Z2126,Z3375⟩,⟨(R Z551 u140 140),(R u60 Z1390 60),(R u48 Z2341 48),Z3701⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4075 u91 91),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1019,(R u70 Z1947 70),Z2899⟩,⟨(R u1 Z373 1),(R u96 Z1194 96),(R u123 (R u107 Z2204 107) 123),Z3441⟩,⟨Z599,Z1468,(R Z2381 u112 112),Z3866⟩,⟨(R u1 Z798 1),Z1741,(R Z2750 u125 125),Z3981⟩⟩,⟨⟨⟨Z188,(R Z4112 u127 127),Z188,Z188⟩,(R Z1055 u69 69),(R u71 Z1993 71),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z431,(R u57 Z1235 57),(R u107 Z2253 107),Z3545⟩,⟨(R u6 Z635 6),Z1546,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3911⟩,⟨(R u50 Z860 50),Z1806,(R u50 Z2771 50),Z4005⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4158,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R u48 Z2028 48),Z3317⟩,⟨Z466,(R (R Z1321 u94 94) u122 122),Z2317,Z3639⟩,⟨(R Z682 u94 94),(R u96 Z1633 96),(R u50 Z2560 50),(R Z3937 u127 127)⟩,⟨Z911,Z1852,Z2810,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4057 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,(R u6 Z1918 6),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u71 Z1152 71),(R (R Z2141 u58 58) u170 170),Z3382⟩,⟨Z555,(R u96 Z1413 96),Z2346,Z3756⟩,⟨(R u71 Z732 71),Z1698,Z2706,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4081,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1028 u5 5),Z1952,Z2908⟩,⟨(R u1 Z383 1),Z1202,(R u107 (R Z2218 u105 105) 107),Z3470⟩,⟨Z610,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u48 Z2386 48),Z3898⟩,⟨(R Z814 u145 145),(R Z1745 u114 114),(R u50 Z2754 50),(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4119,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1065 6),(R u71 Z2000 71),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z440,Z1277,Z2276,Z3598⟩,⟨(R u6 Z644 6),Z1552,(R u57 (R u50 Z2490 50) 57),Z3917⟩,⟨Z873,(R (R Z1824 u52 52) u164 164),Z2783,Z4011⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4164 u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),Z2049,Z3321⟩,⟨Z474,Z1339,(R (R Z2327 u105 105) u125 125),Z3645⟩,⟨(R u7 Z695 7),(R u96 (R Z1637 u94 94) 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3942⟩,⟨Z921,(R Z1874 u5 5),Z2814,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4062 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z998,(R u6 Z1924 6),Z2863⟩,⟨(R u7 (R u6 Z318 6) 7),Z1163,Z2158,Z3388⟩,⟨Z574,Z1431,Z2361,Z3816⟩,⟨(R u48 Z746 48),(R u50 Z1705 50),(R (R Z2721 u61 61) u181 181),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4088,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨(R u65 Z399 65),(R u57 Z1220 57),(R u48 Z2236 48),Z3491⟩,⟨Z618,Z1490,Z2398,Z3903⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1768 u43 43),Z2761,Z3991⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4135,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1073 6),Z2005,(R (R Z3210 u94 94) u122 122)⟩,⟨Z450,(R (R Z1292 u58 58) u154 154),(R (R Z2297 u61 61) u173 173),Z3603⟩,⟨(R u6 Z651 6),(R u96 Z1562 96),(R u57 Z2499 57),(R Z3927 u115 115)⟩,⟨(R Z895 u114 114),Z1837,Z2794,Z4015⟩⟩,⟨⟨(R u7 Z295 7),(R u7 Z1122 7),(R u57 Z2072 57),Z3327⟩,⟨(R Z500 u43 43),(R (R Z1347 u59 59) u155 155),(R u48 Z2331 48),Z3666⟩,⟨(R u7 Z703 7),(R u1 Z1647 1),Z2613,Z3947⟩,⟨(R (R Z949 u91 91) u115 115),Z1883,Z2819,Z4037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2420996 ok2420996)
