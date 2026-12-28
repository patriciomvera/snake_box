import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 58829979639883) (lf 1711436585126035516) (lf 141841429446674)) (node (lf 10404224882845128286226) (lf 1108007568621101254) (lf 3244331) (lf 10404224882845128286226)) (node (lf 837765199746654370) (lf 140202699612375) (lf 3473785) (lf 837765199746654370)) (node (lf 516127) (lf 7315742765) (lf 139652607492186) (lf 516127))) (node (node (lf 1433759) (lf 14027432139) (lf 140204310257855) (lf 1433759)) (node (lf 10805813403) (lf 136903762043081) (lf 3375425) (lf 10805813403)) (node (lf 434227) (lf 1859683) (lf 3473791) (lf 434227)) (node (lf 21475328032) (lf 1135037413527748780) (lf 21475328032) (lf 21475328032))) (node (node (lf 1243008891927830546) (lf 14966972619) (lf 3260675) (lf 1243008891927830546)) (node (lf 270367) (lf 121510733373595) (lf 3391835) (lf 270367)) (node (lf 16644513972) (lf 130307497681093) (lf 117659824472116) (lf 16644513972)) (node (lf 15369576645) (lf 24696946768) (lf 15369576645) (lf 15369576645))) (node (node (lf 86871620378770) (lf 6107586627) (lf 3260687) (lf 86871620378770)) (node (lf 2617548809) (lf 14832853149) (lf 3375473) (lf 2617548809)) (node (lf 8389107771) (lf 13355929156955920744490) (lf 117661166649416) (lf 8389107771)) (node (lf 12101460473106039095364) (lf 141303956299961) (lf 12101460473106039095364) (lf 12101460473106039095364)))) (node (node (node (lf 13020446866) (lf 120410282221763) (lf 17181941996) (lf 13020446866)) (node (lf 120407060603027) (lf 1108007568553853078) (lf 3424565) (lf 120407060603027)) (node (lf 15906218155) (lf 140202699579599) (lf 3219847) (lf 15906218155)) (node (lf 8523341883) (lf 8389500973) (lf 138553766936676) (lf 8523341883))) (node (node (lf 1204243) (lf 14027432133) (lf 1153061708849987774) (lf 1204243)) (node (lf 990879889489084564) (lf 16711884953) (lf 3506497) (lf 990879889489084564)) (node (lf 1482805) (lf 7181459523) (lf 102264782405656) (lf 1482805)) (node (lf 13356277955) (lf 7449960495) (lf 13356277955) (lf 13356277955))) (node (node (lf 10537345173) (lf 16040845519) (lf 3482023) (lf 10537345173)) (node (lf 10805821596) (lf 999920078253801626) (lf 3408225) (lf 10805821596)) (node (lf 11584834534455804051482) (lf 127558718603460) (lf 128654940913716) (lf 11584834534455804051482)) (node (lf 47833655337027) (lf 2023651) (lf 47833655337027) (lf 47833655337027))) (node (node (lf 10330573015638421454868) (lf 14564237461) (lf 3277077) (lf 10330573015638421454868)) (node (lf 58827831894059) (lf 16980353181) (lf 3482023) (lf 58827831894059)) (node (lf 4094074925) (lf 131407411962059) (lf 136352864600136) (lf 4094074925)) (node (lf 128106595147973) (lf 141303956185305) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 1638537) (lf 129207314800843) (lf 210015244632158) (lf 1638537)) (node (lf 837756402579759250) (lf 5973401625) (lf 3408183) (lf 837756402579759250)) (node (lf 7449468971) (lf 1144036915261587614) (lf 3441021) (lf 7449468971)) (node (lf 139650796044462) (lf 139104127639757) (lf 2064508) (lf 139650796044462))) (node (node (lf 1812127763) (lf 15906611405) (lf 17249059068) (lf 1812127763)) (node (lf 2080595991) (lf 51133398278171) (lf 3424585) (lf 2080595991)) (node (lf 12349513876) (lf 15369789603) (lf 125354526933016) (lf 12349513876)) (node (lf 15235342531) (lf 140203773485231) (lf 15235342531) (lf 15235342531))) (node (node (lf 1237015) (lf 663631) (lf 3178761) (lf 1237015)) (node (lf 124256223805603) (lf 6241869901) (lf 3514795) (lf 124256223805603)) (node (lf 12752216234) (lf 136355080077512) (lf 109963645616186) (lf 12752216234)) (node (lf 118210990497987) (lf 17114783959) (lf 118210990497987) (lf 118210990497987))) (node (node (lf 119309428007061) (lf 14497120404) (lf 3162395) (lf 119309428007061)) (node (lf 129204361732267) (lf 6376087631) (lf 3424627) (lf 129204361732267)) (node (lf 8389107741) (lf 1071986469458690218) (lf 125358687682646) (lf 8389107741)) (node (lf 128106595131529) (lf 1153058410315186392) (lf 128106595131529) (lf 128106595131529)))) (node (node (node (lf 1679533) (lf 6241755211) (lf 141304358953183) (lf 1679533)) (node (lf 6241361947) (lf 8120901657) (lf 3391803) (lf 6241361947)) (node (lf 16040452267) (lf 1585318752055656480) (lf 3359103) (lf 16040452267)) (node (lf 1144019321196232862) (lf 1135037413930598604) (lf 139653681234026) (lf 1144019321196232862))) (node (node (lf 84672462880915) (lf 14027448523) (lf 3187075) (lf 84672462880915)) (node (lf 12819095707) (lf 12765561280206010400794) (lf 3408215) (lf 12819095707)) (node (lf 170428463464470) (lf 59930162274341) (lf 138548666662936) (lf 170428463464470)) (node (lf 13490495683) (lf 139654017433774) (lf 13490495683) (lf 13490495683))) (node (node (lf 5838725143) (lf 14027423944) (lf 3260685) (lf 5838725143)) (node (lf 6778363941) (lf 8389369885) (lf 3457381) (lf 6778363941)) (node (lf 104466155389082) (lf 1925227) (lf 128655343566906) (lf 104466155389082)) (node (lf 117661167575234) (lf 25233924184) (lf 117661167575234) (lf 117661167575234))) (node (node (lf 1269787) (lf 12617996333166656897094) (lf 3359007) (lf 1269787)) (node (lf 102816082649251) (lf 8523604047) (lf 3375481) (lf 102816082649251)) (node (lf 4228341807) (lf 1941613) (lf 138552827412566) (lf 4228341807)) (node (lf 8560262138234951729288) (lf 2072701) (lf 8560262138234951729288) (lf 8560262138234951729288))))) (node (node (node (node (lf 1335443) (lf 58829979607107) (lf 1711436585126035516) (lf 1335443)) (node (lf 10404368998033204142098) (lf 999917878962077846) (lf 3309867) (lf 10404368998033204142098)) (node (lf 1053937981860438178) (lf 122610245099679) (lf 3506553) (lf 1053937981860438178)) (node (lf 1040447) (lf 68726792478821) (lf 1867876) (lf 1040447))) (node (node (lf 1695903) (lf 13758980293) (lf 140203773386943) (lf 1695903)) (node (lf 10537361557) (lf 136903762043033) (lf 3408193) (lf 10537361557)) (node (lf 3959857203) (lf 7181475939) (lf 3506559) (lf 3959857203)) (node (lf 5033730115) (lf 1957999) (lf 5033730115) (lf 5033730115))) (node (node (lf 10268876947) (lf 16040714443) (lf 3326211) (lf 10268876947)) (node (lf 2214830105) (lf 122610245001371) (lf 3342685) (lf 2214830105)) (node (lf 16644513944) (lf 130307766132933) (lf 119858847760436) (lf 16644513944)) (node (lf 15369609413) (lf 811059) (lf 15369609413) (lf 15369609413))) (node (node (lf 117658348617879) (lf 6107586579) (lf 3326223) (lf 117658348617879)) (node (lf 19864518664) (lf 139103053766861) (lf 3408241) (lf 19864518664)) (node (lf 33539064504365) (lf 131407546245323) (lf 125357748158536) (lf 33539064504365)) (node (lf 99135164195684672269221896) (lf 136905775456473) (lf 99135164195684672269221896) (lf 99135164195684672269221896)))) (node (node (node (lf 4899151881) (lf 129207314784459) (lf 17181941980) (lf 4899151881)) (node (lf 120409073885339) (lf 1777753) (lf 3473717) (lf 120409073885339)) (node (lf 129754184655018) (lf 140202699579551) (lf 3375485) (lf 129754184655018)) (node (lf 140200551866543) (lf 139104127639781) (lf 139653278580836) (lf 140200551866543))) (node (node (lf 1543675923) (lf 15906513101) (lf 1153061708313116862) (lf 1543675923)) (node (lf 2214846491) (lf 136903761928345) (lf 3522881) (lf 2214846491)) (node (lf 1387141674136125476) (lf 7181459491) (lf 109961363914776) (lf 1387141674136125476)) (node (lf 13624713411) (lf 8523735087) (lf 13624713411) (lf 13624713411))) (node (node (lf 12147957909) (lf 8781650092566125297862) (lf 3514795) (lf 12147957909)) (node (lf 10805821592) (lf 120960977551514) (lf 3440993) (lf 10805821592)) (node (lf 11584825526706189451290) (lf 129757741859012) (lf 136351522422836) (lf 11584825526706189451290)) (node (lf 47834058006599) (lf 2015458) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 10330573015638421454856) (lf 14832672917) (lf 3375385) (lf 10330573015638421454856)) (node (lf 58827831861283) (lf 1135028616763637916) (lf 3506545) (lf 58827831861283)) (node (lf 4094074909) (lf 131407411962027) (lf 138551887888456) (lf 4094074909)) (node (lf 128107668906183) (lf 141303956185273) (lf 128107668906183) (lf 128107668906183)))) (node (node (node (lf 147339658756124) (lf 129207314768067) (lf 210015244632126) (lf 147339658756124)) (node (lf 981871590655615122) (lf 48934106505241) (lf 3424567) (lf 981871590655615122)) (node (lf 4228243495) (lf 6376104017) (lf 3473789) (lf 4228243495)) (node (lf 139650796044446) (lf 139104127639725) (lf 2080894) (lf 139650796044446))) (node (node (lf 10134659219) (lf 8707854109071898132676) (lf 17249059064) (lf 10134659219)) (node (lf 6375596059) (lf 52232909905947) (lf 3457353) (lf 6375596059)) (node (lf 12349513876) (lf 15772442819) (lf 1245208) (lf 12349513876)) (node (lf 15235375299) (lf 139654017663182) (lf 15235375299) (lf 15235375299))) (node (node (lf 2080579607) (lf 663629) (lf 3178765) (lf 2080579607)) (node (lf 3557072931) (lf 8389369947) (lf 3539297) (lf 3557072931)) (node (lf 12752216218) (lf 16644907236) (lf 117660227125306) (lf 12752216218)) (node (lf 118211393167559) (lf 25233924184) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 6789122479188201341064) (lf 14765555860) (lf 3195163) (lf 6789122479188201341064)) (node (lf 102815948431523) (lf 8523604059) (lf 3473779) (lf 102815948431523)) (node (lf 68723570810909) (lf 1071986469458493610) (lf 1753174) (lf 68723570810909)) (node (lf 8560262142083443769540) (lf 1153058410315186360) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 13691617436) (lf 7315497035) (lf 141304358887647) (lf 13691617436)) (node (lf 6241394717) (lf 14564384969) (lf 3440955) (lf 6241394717)) (node (lf 12819226791) (lf 1585318752055590944) (lf 3383707) (lf 12819226791)) (node (lf 21475344444) (lf 1135037413930598572) (lf 138555109113976) (lf 21475344444))) (node (node (lf 1220629) (lf 14027448519) (lf 3195139) (lf 1220629)) (node (lf 14966579355) (lf 12765570287405265141786) (lf 3424599) (lf 14966579355)) (node (lf 170427658059798) (lf 1603340847750594628) (lf 139648178307096) (lf 170427658059798)) (node (lf 13758931139) (lf 202317522370640) (lf 13758931139) (lf 13758931139))) (node (node (lf 118207768879251) (lf 6107619411) (lf 3293453) (lf 118207768879251)) (node (lf 6778429477) (lf 12839492372788972978204) (lf 3391851) (lf 6778429477)) (node (lf 4094124085) (lf 61030211084331) (lf 136351925076026) (lf 4094124085)) (node (lf 117661570236615) (lf 25233924184) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 50031738724379) (lf 12617996333166656897046) (lf 3424553) (lf 50031738724379)) (node (lf 129204361715875) (lf 8523603999) (lf 3408249) (lf 129204361715875)) (node (lf 4228341791) (lf 7315742821) (lf 139652339056726) (lf 4228341791)) (node (lf 8560262142083443769480) (lf 208915598770268) (lf 8560262142083443769480) (lf 8560262142083443769480))))) (node (node (node (node (lf 1597587) (lf 12175256455500821782594) (lf 141304224653533) (lf 1597587)) (node (lf 120407194837147) (lf 1108007568621101206) (lf 3375413) (lf 120407194837147)) (node (lf 7315234859) (lf 140202699612367) (lf 3539321) (lf 7315234859)) (node (lf 4228341807) (lf 8389501029) (lf 128658162139236) (lf 4228341807))) (node (node (lf 1695919) (lf 14832738507) (lf 1153061708850118878) (lf 1695919)) (node (lf 14832345243) (lf 16711885001) (lf 3440961) (lf 14832345243)) (node (lf 483379) (lf 6778806339) (lf 3539327) (lf 483379)) (node (lf 6644359235) (lf 8523735147) (lf 6644359235) (lf 6644359235))) (node (node (lf 10537312403) (lf 14966972615) (lf 3350935) (lf 10537312403)) (node (lf 270365) (lf 122060556427466) (lf 3318163) (lf 270365)) (node (lf 1531963) (lf 1062977070778040516) (lf 125356405981236) (lf 1531963)) (node (lf 1026932878649893058) (lf 679987) (lf 1026932878649893058) (lf 1026932878649893058))) (node (node (lf 117658348609682) (lf 14832836805) (lf 3178773) (lf 117658348609682)) (node (lf 1400875) (lf 139103053766813) (lf 3441009) (lf 1400875)) (node (lf 68723570860085) (lf 130307900334251) (lf 1638472) (lf 68723570860085)) (node (lf 12101424440460528091144) (lf 136905775456441) (lf 12101424440460528091144) (lf 12101424440460528091144)))) (node (node (node (lf 145140366901257) (lf 120410416439491) (lf 16980476124) (lf 145140366901257)) (node (lf 120409073901723) (lf 5973401673) (lf 3522869) (lf 120409073901723)) (node (lf 1433647) (lf 1004422578034032798) (lf 3391869) (lf 1433647)) (node (lf 140200551866527) (lf 130307900350669) (lf 1917034) (lf 140200551866527))) (node (node (lf 1812111379) (lf 14832738501) (lf 1148553160883421374) (lf 1812111379)) (node (lf 2214846487) (lf 1117012018962432152) (lf 3547567) (lf 2214846487)) (node (lf 1387141674136125460) (lf 15772459235) (lf 117657945423896) (lf 1387141674136125460)) (node (lf 15235326147) (lf 13503584176538449985582) (lf 15235326147) (lf 15235326147))) (node (node (lf 12147990677) (lf 1712209) (lf 3547567) (lf 12147990677)) (node (lf 2886000675) (lf 122060489179290) (lf 3473761) (lf 2886000675)) (node (lf 105015911211163) (lf 129757943210180) (lf 138550545711156) (lf 105015911211163)) (node (lf 1468216364308684866) (lf 17114800375) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 84122774184073) (lf 14765719748) (lf 3424537) (lf 84122774184073)) (node (lf 10994736874783114616866) (lf 1826911) (lf 3359091) (lf 10994736874783114616866)) (node (lf 8389107765) (lf 129207851638955) (lf 139651399532616) (lf 8389107765)) (node (lf 128107132035269) (lf 141303956054201) (lf 128107132035269) (lf 128107132035269)))) (node (node (node (lf 1417373) (lf 981897982156300482) (lf 210015244501054) (lf 1417373)) (node (lf 2214830107) (lf 8120901705) (lf 3506487) (lf 2214830107)) (node (lf 12819243183) (lf 6376071249) (lf 3506557) (lf 12819243183)) (node (lf 1144019321196232862) (lf 139104127590605) (lf 136355146301546) (lf 1144019321196232862))) (node (node (lf 10403094675) (lf 5302214727) (lf 17249042680) (lf 10403094675)) (node (lf 86441664369572614550798358) (lf 12765570287955625001034) (lf 3162443) (lf 86441664369572614550798358)) (node (lf 1482900) (lf 15772442787) (lf 128653061865496) (lf 1482900)) (node (lf 1017924579749298371) (lf 139654017663150) (lf 1017924579749298371) (lf 1017924579749298371))) (node (node (lf 5838675991) (lf 663625) (lf 3195149) (lf 5838675991)) (node (lf 55528894275619) (lf 6241869853) (lf 3391845) (lf 55528894275619)) (node (lf 104466155389082) (lf 15638233288) (lf 125356808634426) (lf 104466155389082)) (node (lf 118211393151171) (lf 3080313) (lf 118211393151171) (lf 118211393151171))) (node (node (lf 7969822186296669536392) (lf 120960776175764) (lf 3244315) (lf 7969822186296669536392)) (node (lf 129204227498147) (lf 6376087583) (lf 3506547) (lf 129204227498147)) (node (lf 1564735) (lf 1062978719843958954) (lf 128657222615126) (lf 1564735)) (node (lf 7969930299079227113608) (lf 1153058410315055288) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 385055) (lf 6241755205) (lf 141304358756543) (lf 385055)) (node (lf 6241361941) (lf 16711885015) (lf 3522875) (lf 6241361941)) (node (lf 16040583343) (lf 1585318751787155488) (lf 3408255) (lf 16040583343)) (node (lf 175926021685280) (lf 1067481769849749676) (lf 139654620758136) (lf 175926021685280))) (node (node (lf 29138736029715) (lf 14966989007) (lf 3219847) (lf 29138736029715)) (node (lf 12819095703) (lf 122610379350219) (lf 3490135) (lf 12819095703)) (node (lf 136901614280857) (lf 1603340847750594596) (lf 102266661453876) (lf 136901614280857)) (node (lf 15369543875) (lf 24696963180) (lf 15369543875) (lf 15369543875))) (node (node (lf 118208171548823) (lf 5839151171) (lf 3211535) (lf 118208171548823)) (node (lf 55528894341157) (lf 14832853197) (lf 3285391) (lf 55528894341157)) (node (lf 4094124077) (lf 59930565173291) (lf 138550948364346) (lf 4094124077)) (node (lf 117661570228418) (lf 141303956300009) (lf 117661570228418) (lf 117661570228418))) (node (node (lf 50031738740763) (lf 12617996333166656798742) (lf 3457321) (lf 50031738740763)) (node (lf 129205167055019) (lf 69825364451415) (lf 3424633) (lf 129205167055019)) (node (lf 8523341883) (lf 8389501035) (lf 1785946) (lf 8523341883)) (node (lf 8560262142083443753096) (lf 208915598770236) (lf 8560262142083443753096) (lf 8560262142083443753096))))) (node (node (node (node (lf 1597603) (lf 129206509478091) (lf 140754468831452) (lf 1597603)) (node (lf 102814874558611) (lf 1108004270018969750) (lf 3391797) (lf 102814874558611)) (node (lf 4094009381) (lf 140202699612319) (lf 3187075) (lf 4094009381)) (node (lf 4228341791) (lf 7315693613) (lf 136354743648356) (lf 4228341791))) (node (node (lf 13825851550) (lf 15906480331) (lf 1153061708850118846) (lf 13825851550)) (node (lf 14832345237) (lf 14564270233) (lf 3473729) (lf 14832345237)) (node (lf 417827) (lf 6778806307) (lf 98966247473176) (lf 417827)) (node (lf 6644392003) (lf 7449960527) (lf 6644392003) (lf 6644392003))) (node (node (lf 12147925139) (lf 16040714439) (lf 3449251) (lf 12147925139)) (node (lf 270361) (lf 122060556427418) (lf 3375457) (lf 270361)) (node (lf 11584834534455804051498) (lf 129757943210210) (lf 1474612) (lf 11584834534455804051498)) (node (lf 1630279) (lf 203416228479026) (lf 1630279) (lf 1630279))) (node (node (lf 1253401) (lf 14832836757) (lf 3227925) (lf 1253401)) (node (lf 58827831877675) (lf 16980353229) (lf 3457393) (lf 58827831877675)) (node (lf 68723570860077) (lf 130307900137643) (lf 128656283091016) (lf 68723570860077)) (node (lf 12101460473106039078920) (lf 136905775325369) (lf 12101460473106039078920) (lf 12101460473106039078920)))) (node (node (node (lf 1245321) (lf 129206509461699) (lf 2089087) (lf 1245321)) (node (lf 120409073868947) (lf 8120901719) (lf 3359031) (lf 120409073868947)) (node (lf 4228243499) (lf 1144036915530023070) (lf 3416479) (lf 4228243499)) (node (lf 105015844126878) (lf 130307900350637) (lf 2031736) (lf 105015844126878))) (node (node (lf 5570207763) (lf 15906480325) (lf 141304359002361) (lf 5570207763)) (node (lf 4228128799) (lf 1794139) (lf 3342663) (lf 4228128799)) (node (lf 1507509) (lf 15369789635) (lf 119856968712216) (lf 1507509)) (node (lf 13624729795) (lf 140203773485263) (lf 13624729795) (lf 13624729795))) (node (node (lf 810733705035423890) (lf 5436465229) (lf 3383707) (lf 810733705035423890)) (node (lf 6644097059) (lf 1810525) (lf 3490145) (lf 6644097059)) (node (lf 104466155389082) (lf 136904835899593) (lf 139650057355316) (lf 104466155389082)) (node (lf 113812943986883) (lf 16712130775) (lf 113812943986883) (lf 113812943986883))) (node (node (lf 101715094446217) (lf 14765719700) (lf 3490073) (lf 101715094446217)) (node (lf 102816082665643) (lf 6376087639) (lf 3391859) (lf 102816082665643)) (node (lf 8389107757) (lf 1071986469458690250) (lf 119861129461846) (lf 8389107757)) (node (lf 128107668906181) (lf 136904835801273) (lf 128107668906181) (lf 128107668906181)))) (node (node (node (lf 1679517) (lf 1053955576194228418) (lf 141304358953199) (lf 1679517)) (node (lf 1946378261) (lf 5973286937) (lf 3359035) (lf 1946378261)) (node (lf 12819226795) (lf 1585318752055656528) (lf 3539325) (lf 12819226795)) (node (lf 139650795946142) (lf 139104127590573) (lf 138554169589866) (lf 139650795946142))) (node (node (lf 10403111059) (lf 7449731147) (lf 3162371) (lf 10403111059)) (node (lf 10671579287) (lf 12765570287955625000986) (lf 3359063) (lf 10671579287)) (node (lf 170428463464486) (lf 1053967672365564066) (lf 136349643374616) (lf 170428463464486)) (node (lf 1613893) (lf 131407344681134) (lf 1613893) (lf 1613893))) (node (node (lf 5838659603) (lf 14027440332) (lf 3244301) (lf 5838659603)) (node (lf 3557138469) (lf 8389369933) (lf 3424613) (lf 3557138469)) (node (lf 12550750362) (lf 16644907208) (lf 1523770) (lf 12550750362)) (node (lf 113263121064130) (lf 25233924184) (lf 113263121064130) (lf 113263121064130))) (node (node (lf 7969822190145161560200) (lf 1761367) (lf 3277083) (lf 7969822190145161560200)) (node (lf 129205167038635) (lf 8523604055) (lf 3252619) (lf 129205167038635)) (node (lf 516155) (lf 1071985919098699946) (lf 136353804124246) (lf 516155)) (node (lf 8560226109437932765320) (lf 1121531562716496056) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 148439304618014) (lf 7315628109) (lf 140204310388927) (lf 148439304618014)) (node (lf 6241624093) (lf 14564384921) (lf 3350935) (lf 6241624093)) (node (lf 1450158) (lf 1585317652275527712) (lf 3441023) (lf 1450158)) (node (lf 21475344416) (lf 1135037413930401964) (lf 139654889193596) (lf 21475344416))) (node (node (lf 29139004465171) (lf 13893198023) (lf 3227907) (lf 29139004465171)) (node (lf 14966841503) (lf 122610379350171) (lf 3359067) (lf 14966841503)) (node (lf 12416614552) (lf 128108474425541) (lf 109963242962996) (lf 12416614552)) (node (lf 13758963909) (lf 24696963152) (lf 13758963909) (lf 13758963909))) (node (node (lf 118208171532435) (lf 5839151123) (lf 3244303) (lf 118208171532435)) (node (lf 1425575) (lf 16980353243) (lf 3342703) (lf 1425575)) (node (lf 4094124061) (lf 13355938164705535475754) (lf 139650460008506) (lf 4094124061)) (node (lf 1646665) (lf 141303956299993) (lf 1646665) (lf 1646665))) (node (node (lf 50031738707987) (lf 135804653068439) (lf 3162411) (lf 50031738707987)) (node (lf 129205167022243) (lf 122610245099727) (lf 3449251) (lf 129205167022243)) (node (lf 516143) (lf 7315742797) (lf 136354072559706) (lf 516143)) (node (lf 58829979623499) (lf 208915598639164) (lf 58829979623499) (lf 58829979623499))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe0c19d46cd86460cea365c18908291b2601083b88d8f09241dc86c580420c422f4c3330795143e2878295053214aa287c537052e15a2283c50f0a0d16161be83850b09146e13880a704d913d616e84f48a1f0a3c14c852c874306ac0dd83a08a0f15dc148853689ff1504147854a89ef05941c284f70c360ff21d0c36f09a20e8227bc0db0bd113d615e82e109a2006a279c21304160af40e2826c89e3048c06d812a89df05dc0cd44ed842606d2273c2a509bb0d3c1fb44d186de04241bb44c18636127e27383c08003127c000401f89ba007a221c4dd0885110626e8440887f13dc21f446789ee119a23fc50708fd118627f8460897f143c27744bd8a1e130224cc50f0931116628d8458816b146c05a44ad8a3612fa24ec4ad093911e626884bc878f13d41e3446189e20f1a22cc4ed078d115e27983c6816b11e405a401f88c2007a009c4570025110e22c80128003110c00044418882000221fc43f0001179619a85e48d870a3c1eb4193879e064a354c2230d511b06063819c8d7f084416244e189c2104a35ec21104951aee1b382ca891313fc24444db8a1e136a35cc3cd084d1ade05d8152898b03dc0a842d98212040a0b9c2d902e60ffa22dc013098a116a17ec2fd04b609e228cc37d07f913a612a85190ca9139e27384e9099910ee21d8000878b0f1432d46b585a60fea359c0ff02a11ac61e783f6841f083c0da439b877a0ff42ff84e287330e6400c839a8bcf005c00a839c832702f405f85e68323064c01081908b9f0ba42e746af82c21562277c4ef078d1ab614e826e8d570c8c2c646a98356085a25cc3c7097209e2353c43508491a96091812a8d3b10bc34e46a382421742350c38307f50f761ee83ca8d3f0fec1bc834a8d3b0f34212469b81fe055a26bc4ff09ad1a660908697040512c627f84b08d2f144424981388c430b040a944118c42104234ac693094d199614686648a1b143c28682028d2713a4273469184aa0782321c64309c91a3e1e882808d1b0f441e5468b87a2109232cc37b0cb1117e22f801e887310e41e94689865a0d2a343c0c7063d133e26884ce8d0b0df41fd4683811e0b341b6c36d02ad17d6002808f0be91a060a8836b079519fe1e882848c3b18740954679818e196c33c83188cfb05941ff467b89f60f5233cc4b7098d187e1ea83850871113e227861e8cef145c2fd812a8a330eec270c5190a36138233ac3b906dd19ce31d84108ce310e41ea460d8c1a1442336c5ff0991111e14a866d088e0f4a337c335079519b612a8295062d19ae090812a8cd300ec334444b8896133a27ec29909f9050e0a0804b028519a60db82708cc7198c1e5466785461902332c255062d13ae0c18637026e147c249c4ff0925112e329844b09d5125625e84d10929198e0018005066d12e625c850f09dd13f606383d70632111e22384fc8cc30e94208465f85be102a32ec5d90679196e02a827a8c53031c314444f889e146431b465986460cf22fac217059912ae1e885f4889b11342554657874a195617b84108b6316c426b465384aa0f02328c177027117de1bc840c891f0e0c1fe446b891e146c235446d8bee11b2327c3230a130dec19d443b8a1210ea326c0c70341115622a801e8c97048409c4649818206040cf464782b60672322c267026916ce091815b0255114e2298012887316cc27e4437887210da101c16d07fd039e07380eb056e0ad403d807f040607fc2e344b58a0e12d2246c44f0a3216f2171c2e505c5118e246846307a9190e30583d2896713a42594641827a0fd231fc13d07e518f61fd863b8bf2142a31cc2f70c6f060c20a44bb89fe12ea25bc51b096d18d615483f68c670cb41e54631808e023c01c462f85be1032316c26b0269118e2268504888b007c22284628c5705940a4462984aa0c72313c25b05de0ada312c08f0599188e0d481d68c431464227861f89f20f5223dc4ff08f5187630d83fe868b07041a2461b8b62122230cc2f70829185e08d8026888f111c26546158946121e287848689ab143c26a446f89a211ba309c1c1069118460df826c8c1f123c28d84a08c1b0f54305c44709f911c628384708c1313f427f84a488e70f3c2f3445d803e020c22e850908e5181e2278519082911f60b083fe8893112423e460584220b32301c40905ce0ba4300c397003517fe287850c8bfb0a741fb45fb889a1232245c4d9091517e628d85188bef13fc27245f586020a222f9c2d307fd17c60a38497889e125a2f7c38b081117b615283f08bd70b3c15a45d78bae121a2f4c12302ca04aa098c04b027a04c22f3c29d0509178e12385e28bcb03fc1bb45e3823a009a2f0c18b02a5177e08c81508bbb03bc0aa45db86620f2a2ecc4d50baf143c27d45b78b6e00022eac3d1031a0c2c21645d382a602fc16344d9889213622e8c0550271173e173801a8b9b10841e542e385c6006a2e5c11b01a1115622e843d802610f422a4437886e00022e4c33304260dd22e3c001002610dc28384528b8b146c24745c3821205422e0c3930722006a2dfc305058916f60c484128b770e142dcc16d07f9073e0e7820d036916de00f843b0a1211722dac45d003d16ce1fd85b1888e14422d7c1ad03560dba2d6c047026916ae02582708b53012c09945a7851609b40e085a5851e0a542b045a3851e15c22d0c0a30035) (q (ReplayFast.packedGroup 6 0x7600e854683cb031c0cf4163835604ee11181c4807f0974139401d803a00fc1fc843081c30b3c137403f807a167c233815b02c6056c231803f02b6048c09686a50076086c145831509de129424984b105da0bec13886dd036e07041e7828108e615b40e3805103ca038409d421b82b6048c096803b007e0bb41dd82df0dba0f3c14e828109de09c40e384a5036e070425886910ad900fe0ad803f02c7162c23184f0807f056c23181630516056c091812d0d4a00ec06982fb0b0209d416784ef094612842548499097a133c10d80c500f600fc15d831b02920984128817902f616da10dc15b0d4a034c091812d08fe056c35280d3024604b42568459056e0ad403f81a70b8e1104129821b08d21304241c0c7008111fe01d828b04c609841388441038211a42b68297008109d614586ad04ea15ec0e0828d0ad9058e0ad816308c7121c25184ee82c7056c091812d00760eec16782df0b02058c062846303421134269416382c6056c23f8483098e128418b83190336094412980c102f21152241c123095a0ad422c82b7034e01fc2e382530436127c18b447f82b61a940698123025a098c13085c70882094c23483170082134c226864c877709cc13782a90a76193425284b10775119e01e859d02b60f540bb870688c7031404e831888270a6c13643bb836e0704231856c85f70b7c13742f9891204b20f1c2ab09b905ce10f83ba812b186c096403d83c60594091803d05e60bec0be809502e60be4288850b0912125c09686f90291025617982f90a2e1134041403d82fa00f404a841486bb070413841e383c61bb41ae812302fa056c20a819b05da1b7425284730926014409c41e386ba0abc0be81e3012a104a231c25503cd104e09184150c320bb42bc847300a204e42e284a10dd5078e0be82af03c6025420941e386ba0abc0a283a303c6025416f84150c320bb429682c5058e09bc13682230356097402480430b42024401180090e421aa20f1c2df055e02540f1841500f20bb4163445d854a1cb216bc2d70589116e2338040888711fc076435d8866007215dc2d505750c4e0ad86c081370a3412a866501360c7215dc07b056d086615b821905750b5e05d82ca84bb028c01a804e83c7048c0ad86c10292072624c84a28223056c0a4410587161032059c38b069502ae0be8082803b00742a3408382c21b0200ec593003a11740be857d007b0b4c179867d0c76105200ec111055e048c22e816502ee05cc00e84850bf6171424b85170292051c33e83fd020a0b5c2218477027202c40188082803b02ac2ce817302460594096801d0a22142c28b8493092e11340a486c1005a01042328471027202c4041401d82ca048c096803b02e619f41fe82cf05ae1ab413782730af60a2c15482a5036e14ec2b6803d0016171c12e81c903c6058c22d84830d4a034c0918149028e1cac00e80b306ba12e2055c1650e32162c05585fb0a2e141433e83d7059e118a055c1650e32162c091812d007602ac33e85110c1617c41eb40ab82ca048c096803b02c61c642c58173059e0b5c377826f04e6004c24d828b0382119c0a483d70ada1cac0168503016202ac020846f001601aa0f1c49b096212ec0f1831304f117c614582950dee09c2231c28b052a1cb42b643ab88c604b2088c45d02fa05cc08842f985f205ce091816502e50446157812302ca0eac288850b0912125c2fc812d0292105401682fb010611d4233811100810eae15782f98246059433e82d70756105428f851d0912124c24c81490e5602c409c417382e614442858489092e1c72088c2f905f6048c0b283ab0a22142c24484970bf204b40a48147082600f408843ab85f20bec09181650cfa0ff416b85f1087a16d41d584130a3e147424484990e5605222f8c1230be1097e015825f04f514b614e82a90a590d761ae80ec8e5f07041a6472d838209b22e3c6a502c6034c2e3472b8246058c0968443005a11dc04145d78bae0f5a2f8c163020a17c42424729859e102a393c40b08120e5c17147078e0e1412392c1b706951c8e15081fc8e43170438fc33501ea0dc238ec12d012e052238dc32d071e0d2a0f3c00b03cd1c6606d84630d491bbe244860b025a0f5c01d828b04dd1176377865f0b210256292844d0a3a126428f8489024605f40ad80948223044422e47178082119c22f46f9805a1be238ac2410d51058e09181628e270bb402884728e23098c21f470f8b8a04e2386c29d079e0fc2377c6ef0b261c2e179857c891b123427c43298652098425f46ef8dde164a384c29f04d91bbe37785468e0f11340cd416382c61c1606b812a8e07098c130807d0b6d1c0612a86fa8dff113429246fd865a0e2c1a346fb869e159204ac12d02921b040ce8095005a02ac37cc0830082119c23a46f7838215b237ac6530ad91bce28f860b0d851bc60de81b48ddf1b2c376c525089a1bae0be86e982b6066a373c041088211a2372c5c108111b8e24384f0895f0aac1fa4235815a00c404a808080030c9c00041cd897e1472000c235039a000425746e18a860bbc2a044f182b613c236ec6dd0dbf0bcc17b856e8dbb15ec17785808db7049409b40f181e20dca36cc17702c2066a36bc25304a2115213ec05504f91b56063831a8da709140ee46cd8d9a16641c1858a8da302ec04846cd8b321b342c546cf8d56) (ReplayFast.packedGroup 6 0x1f5604780088f9f1d243e782c48dff156c2ca859b0dfe152a3e1c04304dd1e76091879c884310840c845bf8ab6152c091814881a30114068455986fa1562210c1bb067e17343e14111824604420ddc421000e1e8c04787cf0116053410f85bf032e045400481bb01a116fe0c585bf004d1f3e0d58008884310840c846cb808e0022055c5550b1614c405586ca8843001c3e184210f9d1f4e0f7826e8f9f1f3c0d683ca8f9f198c00447c38f4602e416286a9004a063a366c0350f8514262c485090b2d185e2c283fc823f1b342cf4007823e087c013800702361f3c30b411b8662046a30bc007023e087c01387a30116045408b8355037e0346085801a800f047c10f8027022e185c003833101a1001e3e78021000e07bc00187a30f8609ba003c021000e000c0e2801701221e8a37fc37d0eb102ae37f80aa8f9716143e585888fa30ff42aa81650a891f3e19a87c68237046c07c80d08f9b062c0c680268f970dec2cb4129825216323e4c7b108291f1e08e811706e11f160128198803b00742ab47c3814602422d2c5a50ad20a342bb411f823e1f060128023031d193e32785888c57048c315464f8c9e165a3dfc5570dd2151a189c5570a8e0c4c29947bd83de07a4140411f804a131c0a6811f0662037a08fc4c7011605341aa81bf023d1eee3d685850b260c5428f87b989ae1ede19d85828f6b167c17b85788f67164c3d8c2f70ae5195e2c985730b1a14cc32b86ff03c91ebe0a680df81be03423d6c6ab0b05047e08f801a8f570bdc2bb411f804a047a2d1c5a30b0d047e08f810a8f530d4c3d3c1c106ad124624884fb07a614dc3518576830f061c2a547a58b2e17642c441878a9217642a240b7832e054a032c0b7006e01920c2c185030e16d23d1c4c70d520b2a2ebc27304da00ec14585d70259190e14a86430ca51e8616785f68f3f016c01c448586360dec242479d82ca1d641cac3950291044e14d81128a3709c428d804e8f370b3c1364799899e0c723cbc15f0dad1e5621a84288c130a6430481e48f27047c1cc810a8f230b1c162808b0416006a2f8c4a50be11e3e06385c68c7f18fc32082ab06a902660bb80988be718342f9478d81f6009a3c5c27508191e260ab80b9012507fe0ff8454828704bc0a181348f0f03cc0a8478580861d3a352c15702a202e4352478385c20b7400d473d86461cf23c0c32f066200223bfc3050efb0c1c013477b845e08c41394779830604e23bbc3c90c25026604c83d48eeb0f6c0bb80988ee717041b844ab84860b3425582c50ee3029423e46b7817e1ada3b7c2dd059504061b7810106e51d861e4841f06dd040619a811702011b6e20582e90dc90b9617286e488fb02dc3b0444386fa152210fc0bf01720b1a0b3c08b02ad044e0e98280819b008c01281968133141422684f90b8a13ec24c85ff02c2049423e874702ce1b6c0a48147043e02641be845302260334221476d87f618ec31b46738ce61a823b5c1250a791da611282168ecf02f40c74765859a0b1405280908ec70e142aa4761806e024224bc429092e109211cc0f902a1088611c822104ad017602e82848ebf04741db46cf86f20dbc2c24497817a178a094c37b092d00f6094803c876b0d6436743b3876600941da475d881e007201ec40f00790e860d683a08003069c00046f1865e1bc23a5c23f0e951cce1a0873288c700dc231475b808600e23acc16507f91be60c186f88eaf05b411b47558d260f023a9c1610e8e066c2774751851e09ea3a7c2a704dd11ee1e683ca8673002c0638255063a132c266847b09621a4c07181e70672194a270c3a509c20ef233bc0db024205b433b85b88e9b0f3c1e5474b835e075a1d0c1bd07411d2604782c68e8f05841fe4745830617423a1c21305891d060d881dc8e7f023c0ab473d87060cf239dc121097d13661c284d906751ce602382728e6f023c16544d989b2144c1fd4735835a0712399c1ad0ded1cc616786648e57012c137413b8b5e04ea390c177024a13bc0e481468b97172c0a8471d831603f41d8842d07920dc238cc13d001d1c4614e826c8e0f098438846098c120f5a2ecc3d50bb2193a382c047009a024a263c4c7058d1be6090813682ab02940aa46f7845e0712377c2a7009d1bb611182148d4b02940494697809a04d2201c16d080501a602a806884f7096c177827a8d230b14336c24906dd19861d783050859066e2ff84a28227044c0cd40b3865a02ca1dfc255077d19760b487048cb3062c0a8464782d2066a311c29f04e1186e08e81968c3303f40c581588c03060c29285fb889a17c60b6819a8b8f0f5c304819c8b6f05dc323456d827e0fd211bc09507f9081616f8272834708dc0d1820488b30f5422c84f88a5b0bbc332412b81ba05a409544dd81b619741ea44d3817e02ec0aa4327864a0c9c21b421b84361992263c241059512e61c7838d0035127e0d481dc85b3054c0ab811705b112760b680db08fd0eee19083bb0675126e0c181210d2e16e224bc323074a0cec242c3bd09aa138a15dc32305760c6a061c1710186068223fc4d709120f0e19e83c30255119e1e7829d0501118e05b806088af0a1c1228622877706dc1364395893a145a03dc07f00f601021c4c1e90352071218dc0db0cb10c56330858c8577136422b4275872a18020b3c16707120ff210dc66d07f5))) (q (ReplayFast.packedGroup 6 0x47c0558005035606b41668091004607bc1b441bb89b2160a08fc6c7057a01d411681d90712119c16f82cf000e06dc12c87ad023e06ec28e87b3062909663c186c501ee17220ecc6c700ea1e0c15e822d000e0cfc1a781bd04b202ac13281530582023433981d9049703bc0a841d98766076412580268d8f18841a946c58f06099419a83508c4301d43c18007037a02ac3c383518faa054a132c62104c90af603a82bf000e0af40dc86c4857b01d41a882bd079e08b42d783510ce70f3c0a045af8e6a0f2a15ec2bd00ea001c15f81530cd90af603a82df00ea1e0c36482ed059e1b1c15e85910b26163408d86730b050af603a82bd0b5e0dcc07b80aa8d9301d415f8007037a1b160a980aa86a30d44362449d893a1442362c075000e02ac099c2bf02a501d609981bd00e918fe0bb855486a306f41a8447b879a10a2099c6c90156001c20681330c7e1f3a099c7150e6e0b5c099830508f60022099c7150596022c16b81b70d8a054407980f9004e0bfc09981c300351b2605580070d9213143c846c9800e02ac35984110d791b1638a86bd8e6e002231fc78704470b1416382230116006a2d8c0f301bd10461618152874b0e9420845198b26060c32b449182da146207fc0ff02b111ee11c802680e304d4038812e87730ed42d8848e83df0dbc23d83b8815718bc05541e9804a1b1209dc0bb04dd02ae35e80ab06a904ce2c985910f621eea055c66d003a19b43d486bd02760b3c13581330b2206dc05581e90b261ec4055c4310c7e0f2c19084d9015504ee0f7826f027619d20f4c2ed0f7904ee0df87a903de09bc026801b008e07a435e866d02761b241e7866f09211b2600486c70e3d01de2c88593023601dc28e85ff0abd04ce1f281328d7b1af4336801c8d7f1d742ab467581761e8c35480230d99173623d85cd0ce91af63d4833f079619f61f2812e8cdb19b43d4842f0cbd19b6336867c8d5f144424486918b0613c42a3467d8b22155c2c183850ea519b63d483cd0281196e2c8855f87fe0fec1be86ae8133157c04c859e806f00dc004465582ee157a0bec17d0aad18963d5859c80ef16f403b45f5809209ba2e6c2110d211666108866c8b171b1c162414b8ae6043e32d853281db052c0a4810f01d9050619f83ca80e7050403945598d521424182842a88f70dbc08c837482770b14108826f02761b2423d4549870a1d62294c7cb07a613ec26a85ff0c9e0cec3e8450984861aa2248c287006700cc0044371866a1e341b844218842006a05dc2c501760b2a23dc2c70b4200d4210c71f00110716090876a83331e8c17d80bb81761b3208fc58b0b32167c08f85b10d4103260b181c5045a0b12003c007037a032208dc3a50b190326003807583720d52003c7a900ea001c08d8199067e1e0c23d80c88333046c003822d00ea0e240e2878303da03dc0cc80c9066a1084160815688430dcc08e83b9049218940044199831606340c8c191004d046e3d48421067e07c423d819700ea1ea4003822d08420cfc23d826b02360662210c007059e06dc16f83688203100c080441f8f5a10821b4c7cb0a1216421a8c1b906a109fe0c580d084cb03dc1ba411b867e01d4003822d004a046c004808f007217d413f83ca83e302fc3dc4199804a008408d83110bea00220cac33508f9045618081150bc61a2a0c8c305075e1af208ac3010d1d03263e380f706e20dd410883b880eb01d40c840778caa154a03ac077067e11ec003811500ee0704135826505be06540648077067e1f1c00382cf02ea004424881410ece01d20cac62d000d045603b833f0d19029600282130149032606480bf00ee0cfc08a81950e9a1afa0cac7a700ed045603b80c9067e1732085c10b0ab20fea085c67d02031a142a440a7814e04d2064c0070f061ee4085818e80ef04540038077057a040405f818e80ef06440038115032a06e413581f103de066420f83cd00ee04741b44077879a1e0c170871f084a0fac03b80bd0f8901de064818f00ee04040048063058200e220fc78305be10d43b0811d083e0da60c780b9059a0da41e544918a0e12442ae859b0a9a14e40ad878e8923141c24885290ab614f40b6878e8923141c0b083ff0fa617fc248854a8ec31c7c21283c90ec21f1c160876708f91f1605c847d807200220cac22d02c6071417082cd000a06520ccc007045a0e240cc83d106020a040f7847c8333045400387c5017e0af408081988f8b0454003822d071211f40f7828105060f2405e87c7033111f60b182e104ca11f235fc7c50621045608a819088fb0a0c23e82cc822b001c3c186bf017e0c14013810b822e045408546bf8f721afc0c747d7851e15e20ddc7cb03751f4e1e984fb0bfe0ffc3c78538814b029416647b9804602e435482cc8d7f001c170802500421aa416680910cc60f341a941298252160a284c7ad07f610863dc8510837713542ff83fb0a110296052819581720242003c195043e001c0cb4195843e108400380d1860a009a003c0d10376001c08b873f0329108600381bb01a21d243a18008832b04742d7800881a3034410f81bb067e1f1c0ca821f0376034419f85cd0f8e1afc01340d1843e03440c7413b858a0b1c0b186cd0fa5034600381bb023a04042d7813b041600240f7826f022a045c0684101823a03c408041bb800e06ec21081bd0f46) (q (ReplayFast.packedGroup 6 0x5b404a408382ea062c32f85910aae15cc0418532800f0f3408e84290602046432f82a90d3e012402183f500de19041f883cb0e821e041cc8355000e0cfc0fa801904ad1a7e1f882fb04e21dc43b441198746047408c865f02a21a7a3b8c3f103de09c234fc5570b2205842c6837d0a66031c34f45ed869e17b23b4c399000d181618286048ec30d0c00d475d84261d922bdc4930c9514c62b886a30a6114ee2bd854f0d4614ea3acc2cd011e12d2373c23f03e5073609081cc8c77151c248858c87fb105431d83fc8497092c00d42098e9203e40778209001119ce090809480eb0084011807481ff008c2ea818d01fe0d821cfc231073d0a06339815683a70a0414286e703a61d62114c281050a1d2c36641fb83f607e41148256854704f4151475988c61c7e1668769058d1bbe08d83150a421a4c2c686ed86f60ef2373c281050a06bc366c463059919d6140874b0589025604a83fe8b8f19d401342e385c61bbc00442e385c610341c885c68d77006c045819082cf0e340b344518696001c1a3419f88d6198407f802682ff05b432640e382fe067a006c45108a6003406b80e28d5f0c1c0c684288d3f0ef434a81a08ceb063407f46518f9a03fc30cc02708d711ac047861881ff023407f861580420c1c0d18075842601d2235c3b101fa1d84199821306ed01a606382c908d601a224ac4950d45183e335812d01aa1b9a115c22b04ad0ed614783b489c30dec2704339852e0ce20ccc2df0331065619981948b8f1aec00d441f8b0a107a2d4c3c901bd047e16f811e833306641f443f784d619d21f7c1210ca10b86170871e814b02943a1427f817e09fa1f4c2df04d906ae0d586ec876b05ec06085c685470f3c15183f68737124c25281e48107020c17cc60f059304941da40a385f217c2023c2c9008e197c16f83e904de0b1c13680a3000e170433a40ab8f7e01de30a8690808f01dc16487010b22011c1e685570c6616341be80aa80ef16442ab8583070a01dc2a386af0eb101de2c882c9008e155c2c18385079a0e6c3a383a30a2e1094216844d07d605d40f285a90a65011e2ab85930eba011c03b82c8808f164c2ab875d0b22160c1c285930aae011c08d839a86a30f34319407783de0d0c1a7847906a204bc1f7879b00ed0d460f783508cfb0f3423d84250f821d7a023c3550592011c0dc85ad001219f4337404785920d54152867d04e2011c33785e900111746031803888f30f3c14e85d0878f11e41e345d1850a0a043a5855e848f0f443458429048e1d7a2afc2c50ee20b32164c2c90b1d0e5609281610e8e05dc1ca42c985920d4c2af82c706ae1a7c20685d104e91b1e1a1878a8d3f0b1c0f7811e8ba3028c09a455f85be0b2226dc32f079512d63c083ca89570b7c39f448f8bce10321dac1770ba10d8e02f802686c3008c01083b6848f091c25542c9876a0b2424783b700420d4c0f7873f05ba0d8c10b832f0b2218341b0448f85920ed41a9802304860d8e0f7873f059a1b34138828b07a613ec2ff8591059e157a164c59106a607bc19683b506c60f5427d85ff05920d2a1b1c35f0e7d0b261bc84b906c60fec04282cf05910ed62c8809906a607bc21a842b020e0b3c1af860d0abd0d86167869e86bf1c6c3c1435189721a220f5c3d1085204740f585e30956009a10ec3b70859044e1e88112834706341a84107858e09cc05c86cc813f13542ff84db013d039610886c6813f1a841da848f07061cf410e809f020e054422980e5096a0d7c0d183608f1f001410b478d8ae21e1c29845758af21e1c29c45358a6a15d20f5c301017a02e40f582cc8a6b14d43c3c0c700d11dae2ae854d04b3056c09185d683d70f440f582588ec3062c35980088e7f0b1c3668272868700541a1472b86021a2a02dc05b00111c7e024874e8e3b097413746ef81ee1cfa364c2a704d91aee04586bb02cd0b96172840a813302641a946c789a2181a317c08f0c5d1b1614785728d7f0a9c3954673822e054a336c0f702ad18be021879e8c43059c105837482cf059c00d46078f061e420dac333042606d2246c15302a2022c24644ed866613b2246c0f70035047e1368273054e097204cc09908661c9a04cc48d023e02642ce439b82c20e6a246c48d0b1d16ae15385aa8b870a2c2d58506891b170c08f81ef091a1a2425c838f068512362ab83d5023612322e1c11f0d7d07ae14481eb05090e261ee8783007d0d0e026838883df0d0c003411f83de047c25c858f07aa13e42fc82e10b26022c31b82ed0b8517261fd85908b870b241b38156823f050c0f7834306ae047c1cf8017044e08c439b833e823f047c2e145af830616721eec783058d07be31781ee84cb1ec430341ef83de09941d9c5ad0f010e263c18272836b07440da4209858e0b140458209003507be08f826503de1e021b4c08d02a5047e08f858e867f1e0c15ec2730dde09b20e7c1cf00110996003834a823f05d408f42598e960a22106c26d04e6012c15641ef811e054a0f6c20d004d07661e4834a823f0f54305811e8323054c0ab81170205047e2a385f10b2102ae36c8695078101d6013808d059901ce0b6854a802300440394007815619b436382bd00ea08b431083890156001c1e6847b0f0616bc0f681b902a6047c1ee8787066d047e046871d032102ae15e807503b20b7c17082cf036e) (ReplayFast.packedGroup 6 0x440c7826b026a004416f800700e1063e00385a500220b7c1678071031e06b42d683c9033106b62d280a186960de405041998b4a0f2c3c0818f8f9602861e984fb0bfe1722038c5a507ae13ec2ff863b0b210196198834680230224162874b058e09fc1048089058a001c008843500ca01c42ac81f1031d01c604480650022001c2d282c700f208340d640658022001c21a820901120b141638749011a07b4004802704861a9c21583c90f5d00460038089058e0b1410d804704b206641fb82fb055a01943c580a100e2004212cc16304b1086e04480070b4a0b1c045840d04ea0f4c2808693043509fe1e8867505120a7c2314209804a022416286a900421cfc1048658843715942c6858306f6194a0ccc27304da0ab4021878106910226003830101120b3c16f81990b1e16941e984fb0bfe196a0ccc30501120c1c099c133004d022610d808903321e8c03c85910b1a155c1be839483a71dd42c841ad8aae0f5c27d84990b22151c0bb862a8333001c180808904fe163a044c007060206b410d8199055a074c0de8727083202242ed80088113001c18081ad0436066415681d30f4602243c541d383a609ca10dc1ad060e0c14003858f04361c540de81a98e6e06a207cc02701f21f340a8421b800e086c180827f841a16442a3812102da175a10dc1ad0602001c39384190bb6086c38a81bd0d79086e139826d055a074e024878a835b0c041768007043606b4180800703a606dc3d1827f07061064205427f8f5a169413f43838cc6123c3684259841a163c11cc55704b2151a0d6c00706020bb410d80070f5a0c042d281ad083208e40db840b04ff1f2c1c14239841a09cc01d840b073506b613f83cb0efe074c0d68239066d074e0038301041a09cc01d81d30737163c2c885470242076a0e9c20d081a0de40e943838b1e0f4c19ec4fb09aa1eda149c58909ba153211bc7470aaa19dc29e421b859e0b7c10d42298b0e166c2ad84f70a95086e2d287cb045215a42bb821b0b3508a61e984fb0bfe0fec223856a8267062c09941fb8b2a161c1c1859a83b705b41d541d383b607ec19181d283f71654321856683b7161c321856283a7074c27286530ad2137429f41d389ae182c19e83d501b6152a0d1c4f109160c6a080c0c5033903c6002808f0346018c3a4803984ce00e2055c5ff020101ae24f81fa801709b413884f500860ccc0044007800e10bc2c880ab079a002c180829d08ce03fc03580f103a6044c0e8862f0353009c004818b047103c6055800b06020a741e682290cea04c431782cf096a119c0788623007606a2035c3cd08d619bc03541a98a8e04760b6867281e306a4064400b8156002c07882a5069e0704309811d060a1e0404782cd04421b9a078c3cd001618cc00580f10b1a159431d837d04aa067e3aa851281e30f3405585db02620f2c19781a30f02018c318400b800e10bc05583cd001603c43e5819f0262160c2a3849d0c75038601d80e0833f1f2c15283cb0a6616342c180c7033e128c27181a101c6192406183c102df05bc36b419f89aa17fc1dd82cf0d41034618283af0422039416683330fa9002e003842f01560f3400580d101e319bc078846b00d701ac0138333060a0ebc07240f180461852068c13105521f2c2a3816d0b1a160c09083b90cd208da035c46b03460024013808f0c09002e05583cd0796002c235866f0bd2068c01383050d060022005c007085e1f2c29985730aca031c149800b00aa194c236806a8157155c06883cd000e10bc09885470b2202ac319858d0922145c22686d881a303c40238007085e0f34068829d08e611e402884630abe074c16382cf0376067c2ae8539024a05dc1cd813883770cb4309419f84420f340078723036e0f2c19081ba820f0f743c1871c81a3001c21780d081e3001c21783cd06020c14183841b020e164409880f101560d3c08e40ab8aae05dc05540f183b618cc15482ed09e603c42a985510ec6067a078c2a909e60edc1bc80270d9e0dc4078833300121e0c3e143b789e60e5403c82cb0ede13d419a83330e6a0be600481eb808609c20edc131038a0aa4176854702da16341be8491046e145401d84cf04de15cc3988564833f086c167813a823b0a9422e81c10c260b743a0825703e5041e003842f060203462c885330ae6155c052c2f90db1001e1e68007014a067c23586af020e03442124107875e1f32052c007079a04741e680a5000e05d408385ed0156155a083c10705520fc41aa81ef06be09b2083c65f0a8e16440e2813f07e60d540f7835f04e61a2401d83790ead02960ed8007079a047408380a50e3212bc00741db8e1a0c040f5868a823b10a42138661060e045e1d88026820f001c1e6866f0cbe1f0405282a507e2011c211810704da09bc1d086ca820f0b7427a82570e8218b40fa40a58f82001c1e681db0c66001c1e6835507e2045c21280a5076203240c78767020e0f2c05c82670329045e1e6866f060e108c0c781170c8a047408cc16302320dca08ec4ed0e72002208cc1630e660dda003c3cd000e0094182847b084a090c16282cd0f0604643ac814d0cbe1e4a08cc007060a19f2003c3cd000e0edc3be8424812b06cc1e540698a6615cc034855681071a442ab4007879a001c213872b0316197c04182a90c821a7c0e2854700760fdc2c8826d059e)))) (q (q (ReplayFast.packedGroup 6 0x2e00b808906be02240058007060a022416e82570602005c008877f076213d43a0811e8017005c00882a70efe0ec427a83350015022604f8301002e004404486bf068609cc05d820b0442066400d871b01420042044c09f0112001c139803b0b1e07143b581db0a8d0286003811e813f027400b40898602005c008800705be0fa410282a700e202ec08281ac80e303fc17240178156001c0648011013e07042c3854b0b2a02840388007014203242ad854b013e0fdc00b801105be0b1c3a7807901110326008809f038206dc06480ef059e063c33d40ef81420324008809f038206dc00b8007058a1aa408987a50f5a107c294861709fe0a3c0b285528193004404f81c101420fdc0db800705be0bec3a7828b05360f4c27c81870b8a06a42ec858c813f001c2c780170022027c07780a1008e0d24198832f00120b7c06482cd02661c7c11081f30046044c15382670ba1032616780c8813f001c04f85870a96165407c82df014201c204fc0f905be0b3c05080170022011c04f8221058204cc08a81f2826708fc0d7871e813f03e416f82cf0142005c166809f019300d408a8270813f028400b800701f20b7c167876506c2032404f4115851604ca07cc01701e30044077c6c9007d02ae00381428143001c0a180070b1e005c0508011038203e43c180f104e202ac0e4808f00860b34110823f001e07d2055c017014200440e080f90f0602ac3e6815101de009a078c017014200440e080f905be1e0c00380f1039204540e3837903b103c6008829b054e000c07841c9804a00440e087810b62073a08ac0110516005c05081c101f204541678438838f1a9c3af8794822b0b7c2c840a1800e02842c740f9858e1d2404582bc815706341b440a1822a001c008801701420b7c07c87cb059e071c08980ab09fe0f5427d85ff0805071e00b81c7059a054c38f818d03d9071e046802681570f4c05584fa822b02843c1810b81de196207cc7ad0f960a4a050c017058e022c16287490022001c15e87cf04461aa428480f3004a02842d486a6814300443a482c701160af43d681b7081a0f541bc833c802f001c2c78011002e0704180800701f20b3c16f810b0b860ecc050410b822a03e416f82cf060204cc1ea84fb0bfe042c3eb413387b613ec2ff810b0b21045607c8307060a04ca07cc0170602169c0e481cb022a005c0e483010b4e004439682a703821ce4183830505da009c0c5841107ae13e425b80f900121bc40e3857304fa14ca0e5c01103821b1a0e4c0170022070411c80170efe00440e082730e5a0a9c12e85e0811314dc0ad8177011101c637f851109ae0c6a00bc01700e1063e3e581c8802f005c16f87cb059e063c0db83d509f6072626a85ff07f6193a0c7c01705be063c00387cb059e0c0417680110b8616ac1e984fb0bfe0fec27e8538831f005c16f8301000e0b3c04fc18f0b461f2c30f809e831f1f2c1eb84fb0bfe0fec04fc18f0525005e04f801703920fdc09a41c9800e004400b809f060209cc05d86bf035b088408f8199835e1b4a0c7c59706461622068c0d10b21005e04f83010022001c00b87850a0e06640db818f0602001c1eb818709f613e426a85c5035217dc355833a835318fc2984199800e0c0400887850a0e001418282730176085c113840d0f961dac1eb84fb0bfe08da00bc09f060200440038017036e0fdc3d1874f0da2141c2f3840d031f1eb42944017860a004400b8257013e001c1368273054e02ec10b81af023f0d4c00781f6802f005c0df82bc813f0c1c1828027060e0c140c5818f013e03e40a880ef0d75027e003830100221afc08f818b055e06fc139803b0a0e0f4c281846f09f61eb42ba878d013e14d20c7c18b0022063c0a9808b0495063e00b8019037e054c047833e823f103400383990bce050c0c58307060a00440c7811f042e06a208fc1bf044e047c165418f800a06e419f811f0bb9004600380110b1d03d623580e5810a171a06fc0f5066a037a068c5470aae15242c140c9886a1a2a04dc32d069102161d782110bca034201fc03f058d004607280110aca0a5408a40118136011c00882df058e0324042813b8b821032072c0110136181c0b9813b000e10d400880e5075e171a072c0110136181c0b980070d4e10ac1e4818d01ca009a0b9c2df0726103209dc0070022026c010846b008e04ec06485a5022904ee04d801108d6011c1d88021000e1cac21a80c985be12ac3a186fd0191026e003858f000e026c18085a50022027408ac1d30aad027618383050c31026e16f840b05be0fe400383010b4a0c1c18282ed00220d6420782af013a08340db85650ae6009c0868255088e0f4c28085030d2612cc26781e101360c740e580c1088a130c26f82db075a05ca04ec01101fe0b7c183830506020bb4003809d022a0ab408284f2822b004400382ed06020c14183841b01fe0274105821305be04540828162822b081402180490b82108204ec2df0b4a04ec15682df017608140db80670aca15cc2a38557004e09540ad86c30246043422383b50756140427c809d096612dc0f0825f03961c5a07fc41d05be12341c8840c811316fc0e486c080230044038c0070b1d0046038808901fe004416f8007086a091a07fc01105be01c404483d1000e10d435380ff08521d7c2f1811504860a2414f86cc80e3) (q (ReplayFast.packedGroup 6 0x1e1a004c0870011010e0218008806b00d4004402980520022001c00300c100fe1c5816706a204a41bc81cd03a600fc0e781d90b72144c34986f483b30e2c1a8837902ce04a40c181d38b22164c2a3849b02da01441fe82ed08e61b7a0e6c351071607320e7c1830b3d073604f84310bd9067e2a38701033e100a08fc291023d059e0948103000e00720a7c1890f3904a634b84b8820712e4045838f02520d9c16684b901160a0435b8103004d04a619681670c41040e19680070b320e34066848c8177058c1d086f706dd0126024813a816f02fc0a9408f8f0609b413787a3037e1682027c7cb0b26046c2748564809b060c0b683fc807f060c2a7401585da0ce2002c00705be00541f4820505160aa4152840d000a09d41cb804d07120bb40e68592800b0b7c0028015040a02ec206822707d20aa4027825d007e074a027c01507d202dc32f403f898e1e3a00ac0050cbe0fdc17d82a507be0b7c20687330795001632f800505be001c094829d05520f7c0e78205007e09740f484c70622087c047804f03a600540a785db0205023e16f808e83a7123c02741cf82520a94154828b03920b7c3d1808b0f16058c16282ed039b0c5429181cb899e01aa094c1c905be09b40db87a301161e2c09441c9800e164a047c007011e1d2426385d30621071e21781b58c06102a055c5bb02da02ac2884117875e045a0bdc20103fd05e621380bf084905760bc817b02ba1e5a0d7c44b028d06b62a086e105ee001c2a7409d8b020a4404e41a9839a18da0afc3c106f2057a0cbc15702a202e40cb41998616009a0a3c255028d01160228008831f06e40f941878aae0b24299417f8406066c0bf4173851e0c62053c7c1084e0924214400f8b5a003a002c00f000a000c16f87490e6e1ce4171871481270a4433c400f81261034007869704e9003e0078093014e10340b9839d045e09b20b9c5c1009a09ba053c0a7016f0fb4097406b8a6618a42b2402584da09bc11785a0801f024c20680a7085e04c400c8015072604241cb812f02a2055c0b9800f07d60fb41f0808d08c60fa40cb83cb0e6a0094035858308e60bb437785928127029c217813105be1a942e782e901ee03cc097800907c2024c1e586b70362119c28c40a78816029c16f80b6814f10242058003014e1b9416c8035026902de204840b0d4a04242e74093812602da0b9c78902a105861c286b482bf1c940f34147818e0a5c18f413387a218ca078c2f701e1047e1778678822b04841e340a3830604840514107802a03dc3b940ff84e208b435640ef8af214e414880ee81f70f3c33340f9802a0baa074c0e9028d00460af801081df03bc29c409d84b6027207ac57905a615ba077c59f0f6a03bc31b40f18306105414880ef8a3e124c25d80e5878a1d1206fc1830ca9036e0b0840081a318dc0c1857b0a3d032e25085f9094a124c31b87130ef102de14080b681930a040cb40af859e1c42056c29d079e115c239405580aa0a4413d40ab81b60e1423f40a9865612fa051c16d014502861868007062102660038098813f0d3c3bb409d84ee160436e82d30cf102460c18089840617ec28b4085815e02b409c407185da001c038859f0b360e942cb4071800e10cc32f406d87921142034c0eb028d017e34a81e4808f023438f4039877e159200bc177062500460ae843c801704cc16640078156011c01c80170022001c034800b07a2044c14d828500be01c2005c0110016070400b8069000e03d4050406980da011e00b8305060e009c2358007060201a40038011008e005c1828039060e009c1d8846b0f0a0afc27a83c90eb6163c02881c5086a109c1ea81750e1e13e2023c017060a00e4183802708d60c04008800705be1e140344039802e00e40238085019101c601383b10d4d011e008800b000e070403880170ca2011a038c03900db0b7c163800b002206fc00b800700ba005404582e1020e0a6c034c5070b1e0f4c27c85c50ae614cc2a3855700aa0fba02ec173003500e60038017001600440e08039013a011e114809f07a900e600383010022005c0058307060a0b7c0388039008e106c205404785be0174137804702750176283803b00d1011e0dc8269004e032c00480fb066a0ddc16180a880730b7c008801703720c1c18282e10b82101c20d83710011002e01c85ad002e004400583d1036a19bc004400b8072005c005809105be0b3c00385c300ba011c04d858f07a613ec2ff85910b060e142e4405d81ea005a01cc00b012200e400b801100ba0394023809b00da0f44089829b06c60a12036c007002e002c048801100ba01b428382df00720394044406d854e07aa02ec017001601b4023809b0122017428d828b00da001c16f8089813e0f4c2c7406d802e002c048803901c9017600580910072005c16f82dd0022001c1538089008e06ec0648257014201b41e8805c8193008c1088764814308a436283d3013f13ec2ff80d08113039400b4039802e0b7c16e87830022001c012802108d60ec412b804706be01b404480050d4e0f241e884d100c60774160803903e5022600b8025004211ac0368011000e1d7428d829b011101b60238011054e09c40f981fd008601b43ae867f03b9024600580170e860b14163820b013e0d0c39c801b0122037c0044091804211ac048409f801603c2044c1dd023d) (ReplayFast.packedGroup 6 0x19605f808b010e023405e81ef03e206f4081806508f9022e04680bf058e09ac043c09900460d2404d832f008d020e2bb862505de001c2bf40418082164404183cd0b2618e428e85ff0116021c16982030a8d021e045808705520f3401285930a86080c07080a2811704c4043c3cd079e01040778083004a021c2994083879e15ca020c041024a155c00780798242151a020c3cd079e009436e85930c6e147c2498041001e04c40c34059813a1582020c3cf0ae60f342c98183079a0f3c01286dd0b2618dc28f80790a4a113428e854708c212ec2498489079a0f3c01286dd0b2601042be86f90c96033c02b8327086e160c0d2809f05fa0a342b240418d4612f409b8139019e016402b84650c8e01b42298041025a056c2be82d104320ad404081a7088211da03cc57304b615f2036c16b020101762a0825b0a8500961e783cd0b260094027c13101b215ca01ec0f10a4d0096012809f079a164c01e82cf05be02442c880ab0a8d00f61e78025054a013c01e809f079a164c137803b00da017406f87c90a3e1224041405d81420172036c54701461642027c2dd0c2100f601283cf013e00f41e68593009e0b3c2c2863d00ab18e42b9404f854a023c136826f0f4606e41fb803501e6030a01ec0050b2100961e4804f00aa0014012806d06f204242c8803d025e04d41f28349037a034a01ec003079a164c2a3807902ae155c2de803d0a3901e61e685470b2601e4045814f0aad022e1e783cd0a8e164c0a8817504ca142c2dc406d80da013a012c04f07921144027805501761e0c002837901ae1e8c0e1802500360aa404583cd0b26155c0c48079079e03bc3ce854681af013c3c183c904da0f8c1a440bb8f0601b405d82cb0f46089c3b040bb8f0600941f3812e80ab0154027409d81e214aa027c09d079a0f3c2b9804f079a0f3c2b985930aca035c05d82a901b303c429940d7879a164c17b82cf0c6e148c2678664817702741e783cd079209b405d81630b1502761e4800505be197c1ef83e902c6027416583930049028616f80a081a71b2c1fb80c3879a0f242e58196812315140488588803f19bc1e58333003d03062e7840c816b00840cb40a7885e1b6a052c1b904d9028604581ea807b00f40e485ff0406029c05083f9053a0aa407a80a50a5d029e169850c8143121c2ff8165024604b407083fe81130944178831680ab0cb40b38450809301241374053808609ba014c34f038207340378622803f1b2c09a4011853a1ab40f082708007046c2c980030b220f34008842f07e20aa408d859300060f340088591085e0fc414583a3025205d434e82ed02f214cc00f800f014e02840f282a1039612a200fc5330236164c003857d0746000c2c8812902ea10bc2a3801f03ce01542b9401f8236164c1d18011000616441e6842f07e20a2c09481750d3a0bb418984a9099e0a9403540038236164c00380d90b1a15f400f85330006047c2b9401f803e046c2c983cd0022151c09e8634803f16341d383a90236164c00380d9079a0e8c0b6820301121444285851702ea1224256844d03420314060845f000e15f4090866b0cba034c216817b0e0e0bb415a40038e9a046c2c980070afa0df41d383a901b20f3c00880030546151c0b682030156022409087530a16145c2c181810c3a12b422685db065e117c06980d7034200a438380c5003d000e08d8593000e03642998053000605fc2a3400386fa046c2c9800701b2000c2ab86d90336036a029c3cf002217f2001c11b0b260e8c0f385d50a660f3c1f680b50d1e0a140d8800300a60cda05ac11b0b26031c1d4800701b20bb405a85150a2e133c22686d503421924061816e816b0df408d8593000e036405a840081b30b4c2be40b58746079c20e842f0b221754003816d02a6151c382813480fb04fc2fe405387661a3200fc01f02f611dc04082b88023046c06c80050746164c21783cd0d3a04a40bc8011014215f42b9825b0f82003c2a38121001e151c2c681b50576160a008c011069e159406c8593074604a434e842f03ce155c0ba82ed0b1a1c04029854701f614cc14b80c702c20792029c15b0dd21c84253835b0ea900462c980d9074610bc0f385570b06004407d854703461632008c59301b20e8c094869d0332043421781e70aae05d4176800508120de420582cf0b1a15f429983a7018e079426084a30942094c24c84bd01ce00442da807d00a602d2073c1250e420524075870301cd015624a805482c31e6425440d981b2046c2c8856502c2164c003858d0afa0df416981af033e04c4299416186aa03662c6834f0f96164408d83a90b26160c003857d02c21444289851709ae1a4c226873d01b20f0432486d7018a05c40d041eb83d60a0416382cb0482009a0f5c08d0ba507660e0834f054a07f40fc823b03b10616198818483d30bc4168824f062d079e1e8868b084e062c0cc4187830e15ca0e8c3850e8d02be26a85ff06760fec0db80ae831f07440c741e1845a1cd20ccc3090331049e18182ff004d02a609380a8805f00bc24141dd830617c208fc25b023d076e1a7834483b30704115834c83a7027c2f641cd853a1ac20c2c32f0d9505a624b8466815b02b413840dd870e05a406e83c281d3049421f843b08be06140744129885e1ae200bc0170aad027600385cc810f03c404e40618522))) (q (ReplayFast.packedGroup 6 0x26001858e800f000c2c340058286000e0038003000a155c2a381770dd2006403b40078006001400e4003826200242c98003003e0014003817d0cad0026001800701160022001c03f003e00142ab85830a6605dc2c6800300be1bb2004c5650a660ce400440078aca00142ab8177000e164c00c83550b06003c25284a3094e12242ff86930d22074401c82a30b220e8c29980150d39003e00285570dd207942a382a30a65001e002855702ee001c37581e5001d001e0028557024a032a002c005000e1634001837b0022023c376848509c6151c052801a80230014003858d03061382007c5330262151a002c0050b26002600c8582800b00442b980250b22003c008800703061f242908693000a103c36e857d028a096c00482cf000e000c2c1845d0071003e0078546804b009c01680250c02001c2214025805a001c2c28131007e009c28f8131002215cc0458059051a0092016c0270a3a17fc2dc85470022013a013c01100a9009625d849301ca14ca008c011000e00942c880050afa009c2c982f30ddd009e01280650b2100460088582804b00442c1800700221eb42c280af09c6000c2c283bc8037003c2c8401180220cbc03e40118082176c0088033026a0044019829d04e2016c02080708023004414e804108e60a1c23e8245008600fc0eb4011853a01cc01a8037014202b2005c1210c1d0026090863701a206a4275851f0a3a033c24484bd056e0ad401880b1034e10fc23a802d01460202003c009000e01043404009800e054c0088041000e1acc1e583210c6617a4005857d01ee002401a801b026a02d401385cf045a1644045827105160aa401240278082001c35983cb0bd200d400880f70012006c05a8633026a0d94190800b0afa014c137840d05161644045802580ea151c12d8115021d002e07e80f70016181c3c18027048217a435e4011800e1acc02080110bd200d40ac4011804a0044118822506e50046003802502aa0042012c04104de09cc15286330231004600384c50035001e0208007029a02e42f480110faa00d40048633015600f401280a70b820b9c0668090804b001c0a68011008217a401a8633017202ac01e80090faa009417582070ef60dca01ec26f04e60a9408c4025800e053402085e900221f5401a80b9015616443e68593004a0dcc1bc81350a8e1c2c0264025842a06ac11282728023010433740078d3601042f4804107960db402083cb0c66007c003857d02ea00f40c6818b004e029c2c88045083a0b4c2c88011007600cc021811d08e615040d6805d004a149a008c591064211f4028806300960042022c03d014e16440c6818b004e02dc02083cb064218cc00f817503ce109411e815701ee0d9402282cf012611f4028806380c60aa417c81b709b21a642a240938082010c133856c808b0104029806308fa011400d823304d215b201ec0410796033401e866d0b9e0a0401380bd032a011409d403d819a010400f800702ea164405d803d053a064c049403d8afa164c045809b05a6080c01e40bb808611f405e80c8816f01041e5836b02ad02d614e80fe8157045c30d40078016001c06440538552014a052c5ff0d6902162e78084814705ac09640a185360d7204fc299018e1824326815d07821e8418f409d881a054407b85ce810b0294042409b8a22142c24985f9082a14ea042c26d04de06fc022801a80df0ea42da403f8082139c152813f079606141ae40298a0a113427c85c5030202140ce4013824213ec243812d0a0a113427c85c50c8e192c36080130056116a00cc0290a66006421785ef03a6000c2b2803f028e133434983be807f10bc3944019800e15f42c882d3003100a60e381310a8e001c2be859105a6080c28985150d26133c0148565077e14b400181330ae500a61a7802900dd00660038591007e0a5c2b286fb08ba06ec00c839f0e5d00fe063803f06320c7c0a382ed011609343808565053a11cc0c7835d0c260cc4019403f8996132426684b10bfe1a4c01f86850b1900fe196803f03b6159412a815e81330bbc0b9409784a60b44343409585361cb2049c027061e0a14231828080eb15040558570805b00b404b808080df01040f182ab038201d40378270812308541b9408f8b260236003857c81171ecc043c0070afa0bbc2b9408383aa083a00fc041003d01f602083ca80eb07040fc81fd04761d0430940738082176a032c42f00ca06640f3818b0bbd01c60a0807c80cb01040b4847280970c240894019803203e2023c4050bea170201ec03d0a8100a601481d8804b03c4049854f05a6001c2a1402389ca194a010c1bf0825002e003808d00ca008c03a802102a602fc05e82c7059a002c16782df036604d41e582670096010414180ef0b0a011c2ce80830ed9008603a808d00420fe416f800500e20b1a010c08d016e0234010802500460254166402180ea0194046802100e6049c16382cf0f96163c338859080eb008c03a821305ae1e0c07b84d280e7001c032808d00e6054c05f82c7059e011c3da8086808f18340234087839e15e42cf86f3082901ce2ce80830b3607ec2d7807307f9011e2c283fa804702340038023008e0f7407b80b4808f02fc1b4402380461adc0234065810e01941b44087804a0234043863303e2054a043c08d02a600940468023017e0b1c1af84db008d) (q (ReplayFast.packedGroup 5 0x151c1ea860b03b900062c880090002001c00180050a8e002c050803b038a00cc2ab400b800200142a38003000e070436283d909f614042818505090e1a4c267844d0aae048c0ad812d007609c41538030800f0004003800f0df9001e00180050022151c04685570aca0a54091858d02ee056c1ec800b09f6140c014801304c6098424c84cf03d201a407440038002000c0e080b3000e004400181df028a00142a3808d081a0b3c2e78015001a15ca00ac3d1005900361ea8503099e13e425b8501089213ec25e828f05de09ec01b80990c4e0c5c27e823504a611c400640078002000c0da8405012a1b141ec850308de07043968273054e00ec2b980610a65000e00080110006159400080050022001c20682cf052a0f6428184cf0a021a4c046858d04aa111c044831f05ea009432140078aca06d41cb8405000e15cc1e885db002a09cc384825d032100561a0868c800f0234177802080070cb40da81050b9e041c20b8632800300142a380010aae000c251815b09dd000e0028547000600042ab86e3000d000e2c18001000a07140088547011a00641ac83d509f614142438499089a04ac00184bf04c6098400a855680070c942ab801702ee056c033806d000500660008005038a00442a3801907aa13ec243808d04c2098c282844d0aae056c2d9812d01aa110423485b7018a00ba00cc7ad08b100560ad85b30756035438384370902119407682b3056213f403d400b82b60f5c27d84f90a0600a40098487093202a419485c5099e07a4096864b005603a2001c11100fe002a000c00900220004001801f00320f4401680268007160c00182950ac9000e00080110006006c00a856480370a7c1e886db0cde011c02485cf05ce03dc26280350f9a006c17c401587aa182c2c6837b0045000e00880050a8e159404683d509f6121c26a80dd07aa14142268503099e000c29982f505e2031c0a380e3012e0b5422a4001801215cc2c180110d8a00141eb84fb0072007404684f9096e1d4412d8279007a023412d84bd03be01e425f801500ae0a9c00085eb009100f6008808d04b600142a383d709f61eb439d4039801200740108564806f031416a8098803b021c008c5930012113c179801d002100d60b1873506e900ce0ad83aa8063155c04f8532805b012c08587cd03320872009c505089a01b40094027873a0302008c011081500961c0837f018a0efc21e806e80430a541ed8447059e140434985f70ca5007e1e8804b053619bc3e680850726027200ec2df0af9000e001806a802b00540a5401b8666020a00cc2e70041000e001850e802b000c2834011800610ca007c00306ad) (ReplayFast.packedGroup 0 0x1400480010006151c0b685f30119000e00480010b26)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 5 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h48 h51 h52 h56 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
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
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1866,(R (R Z3182 u61 61) u64 64),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z601 u5 5),(R Z2217 u105 105),Z3521,(R Z601 u5 5)⟩,⟨(R Z1051 u69 69),Z2420,Z3862,(R Z1051 u69 69)⟩,⟨(R u32 (R u27 Z1540 27) 32),(R u56 Z2757 56),Z4139,(R u32 (R u27 Z1540 27) 32)⟩⟩,⟨⟨(R u71 Z311 71),(R u70 Z1935 70),Z3256,(R u71 Z311 71)⟩,⟨(R u70 Z661 70),Z2257,Z3614,(R u70 Z661 70)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2488,Z3884,(R u57 (R u27 Z1220 27) 57)⟩,⟨(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R Z2805 u120 120),(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u71 Z1999 71),Z3323,(R (R Z443 u2 2) u42 42)⟩,⟨(R u48 (R u32 Z749 32) 48),Z2311,Z3735,(R u48 (R u32 Z749 32) 48)⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),Z2573,Z4053,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩,⟨(R u106 Z1733 106),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),(R u106 Z1733 106),(R u106 Z1733 106)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u57 Z2081 57),Z3386,(R (R Z521 u67 67) u91 91)⟩,⟨(R u20 Z954 20),(R u106 Z2362 106),Z3826,(R u20 Z954 20)⟩,⟨(R u32 Z1485 32),(R Z2725 u61 61),Z4103,(R u32 Z1485 32)⟩,⟨(R Z1820 u52 52),Z3085,(R Z1820 u52 52),(R Z1820 u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1883,(R (R (R Z3206 u94 94) u122 122) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z613,(R Z2222 u105 105),Z3566,Z613⟩,⟨(R u70 Z1093 70),Z2425,Z3868,(R u70 Z1093 70)⟩,⟨(R u27 Z1547 27),(R u56 Z2768 56),Z4151,(R u27 Z1547 27)⟩⟩,⟨⟨Z368,(R u70 Z1944 70),(R Z3260 u125 125),Z368⟩,⟨(R Z682 u94 94),(R u106 Z2265 106),Z3618,(R Z682 u94 94)⟩,⟨Z1269,(R u57 Z2505 57),Z4018,Z1269⟩,⟨(R u65 Z1670 65),(R u56 Z2810 56),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u106 Z460 106),(R u71 Z2004 71),Z3335,(R u106 Z460 106)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z2326 u125 125),Z3759,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R Z1451 u61 61),(R (R Z2591 u82 82) u122 122),Z4058,(R Z1451 u61 61)⟩,⟨Z1748,(R u121 Z2936 121),Z1748,Z1748⟩⟩,⟨⟨(R Z550 u28 28),(R u106 Z2158 106),Z3417,(R Z550 u28 28)⟩,⟨Z1019,(R u106 Z2374 106),Z3830,Z1019⟩,⟨(R u32 Z1492 32),Z2738,Z4110,(R u32 Z1492 32)⟩,⟨Z1828,Z3095,Z1828,Z1828⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z1892,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R Z627 u69 69),(R u48 Z2230 48),Z3574,(R Z627 u69 69)⟩,⟨(R u7 Z1126 7),(R Z2433 u112 112),Z3876,(R u7 Z1126 7)⟩,⟨(R (R Z1582 u91 91) u96 96),Z2787,(R (R Z4156 u51 51) u115 115),(R (R Z1582 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z379 1),(R u70 Z1951 70),(R (R (R Z3314 u96 96) u112 112) u120 120),(R u1 Z379 1)⟩,⟨(R u7 Z697 7),Z2283,Z3654,(R u7 Z697 7)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),(R u121 Z2523 121),Z4025,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩,⟨(R u65 Z1682 65),Z2847,(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩,⟨⟨Z474,(R u56 (R u48 Z2019 48) 56),Z3351,Z474⟩,⟨(R (R Z840 u82 82) u89 89),(R u48 Z2331 48),Z3763,(R (R Z840 u82 82) u89 89)⟩,⟨(R (R (R Z1476 u89 89) u94 94) u125 125),(R (R Z2694 u115 115) u120 120),Z4078,(R (R (R Z1476 u89 89) u94 94) u125 125)⟩,⟨Z1774,(R u121 Z3037 121),Z1774,Z1774⟩⟩,⟨⟨Z569,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3441,Z569⟩,⟨Z1034,(R u48 Z2384 48),Z3837,Z1034⟩,⟨(R u32 Z1497 32),(R Z2748 u125 125),Z4125,(R u32 Z1497 32)⟩,⟨Z1841,(R Z3099 u122 122),Z1841,Z1841⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u6 Z1914 6),Z3243,(R u70 Z279 70)⟩,⟨(R u6 Z642 6),(R u48 Z2242 48),Z3591,(R u6 Z642 6)⟩,⟨(R u71 Z1152 71),(R (R u48 Z2458 48) u64 64),Z3880,(R u71 Z1152 71)⟩,⟨(R Z1586 u91 91),(R Z2800 u120 120),Z4161,(R Z1586 u91 91)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u71 Z1988 71),Z3318,(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z726 71),(R Z2301 u61 61),Z3718,(R u71 Z726 71)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z2560,Z4030,(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,⟨(R u106 Z1721 106),(R (R Z2857 u115 115) u120 120),(R u106 Z1721 106),(R u106 Z1721 106)⟩⟩,⟨⟨(R u27 Z493 27),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3376,(R u27 Z493 27)⟩,⟨(R u20 Z858 20),(R u48 Z2345 48),Z3780,(R u20 Z858 20)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2700,Z4085,(R (R Z1480 u89 89) u125 125)⟩,⟨(R (R Z1796 u67 67) u115 115),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59),(R (R Z1796 u67 67) u115 115),(R (R Z1796 u67 67) u115 115)⟩⟩,⟨⟨Z580,(R Z2191 u59 59),Z3460,Z580⟩,⟨Z1041,(R u48 Z2390 48),Z3858,Z1041⟩,⟨(R u32 Z1536 32),Z2753,Z4130,(R u32 Z1536 32)⟩,⟨Z1849,Z3158,Z1849,Z1849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1869,(R (R Z3184 u58 58) u64 64),(R u65 Z31 65)⟩,⟨(R Z602 u5 5),(R Z2218 u105 105),Z3524,(R Z602 u5 5)⟩,⟨(R Z1053 u69 69),Z2421,Z3863,(R Z1053 u69 69)⟩,⟨(R u32 (R u27 Z1541 27) 32),Z2758,(R (R Z4147 u51 51) u115 115),(R u32 (R u27 Z1541 27) 32)⟩⟩,⟨⟨(R u71 Z312 71),(R u70 Z1938 70),Z3257,(R u71 Z312 71)⟩,⟨(R u70 Z664 70),Z2259,Z3615,(R u70 Z664 70)⟩,⟨(R u57 Z1223 57),(R u57 Z2493 57),Z3885,(R u57 Z1223 57)⟩,⟨(R u1 Z1647 1),Z2806,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨(R u106 Z451 106),(R u71 Z2000 71),Z3327,(R u106 Z451 106)⟩,⟨(R u32 Z751 32),Z2317,Z3749,(R u32 Z751 32)⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),Z2579,Z4054,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩,⟨(R u106 Z1736 106),(R u57 Z2927 57),(R u106 Z1736 106),(R u106 Z1736 106)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u57 Z2083 57),Z3390,(R (R Z525 u67 67) u91 91)⟩,⟨(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z2363,Z3827,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52)⟩,⟨Z1486,Z2729,Z4106,Z1486⟩,⟨Z1821,Z3086,Z1821,Z1821⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z1886,(R (R (R Z3207 u94 94) u122 122) u125 125),(R u20 Z161 20)⟩,⟨Z616,Z2223,Z3568,Z616⟩,⟨(R (R Z1105 u82 82) u94 94),Z2427,Z3873,(R (R Z1105 u82 82) u94 94)⟩,⟨Z1575,Z2784,Z4152,Z1575⟩⟩,⟨⟨(R u1 Z370 1),(R u70 Z1947 70),(R Z3261 u125 125),(R u1 Z370 1)⟩,⟨(R u7 Z688 7),Z2269,Z3619,(R u7 Z688 7)⟩,⟨(R (R Z1291 u28 28) u58 58),(R u57 Z2506 57),Z4020,(R (R Z1291 u28 28) u58 58)⟩,⟨(R u65 Z1673 65),(R u56 Z2815 56),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R u106 Z463 106),Z2005,Z3337,(R u106 Z463 106)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R Z2327 u105 105) u125 125),Z3760,(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R Z1453 u61 61),(R (R Z2592 u82 82) u122 122),Z4060,(R Z1453 u61 61)⟩,⟨Z1751,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z1751,Z1751⟩⟩,⟨⟨(R Z552 u28 28),(R u106 Z2161 106),Z3432,(R Z552 u28 28)⟩,⟨Z1022,(R Z2379 u112 112),Z3831,Z1022⟩,⟨(R u32 Z1493 32),Z2739,Z4111,(R u32 Z1493 32)⟩,⟨Z1833,Z3096,Z1833,Z1833⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1895,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z628 u69 69),Z2232,Z3575,(R Z628 u69 69)⟩,⟨(R u7 Z1127 7),(R u48 Z2437 48),Z3877,(R u7 Z1127 7)⟩,⟨(R (R Z1583 u91 91) u96 96),Z2788,(R (R Z4157 u51 51) u115 115),(R (R Z1583 u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z396 65),Z1952,(R (R (R Z3315 u96 96) u112 112) u120 120),(R u65 Z396 65)⟩,⟨(R u7 Z701 7),Z2289,Z3656,(R u7 Z701 7)⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),(R u121 Z2531 121),(R (R Z4026 u51 51) u115 115),(R (R (R Z1319 u82 82) u89 89) u122 122)⟩,⟨(R u65 Z1685 65),(R (R Z2853 u115 115) u120 120),(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩,⟨⟨(R u27 Z480 27),(R u56 (R u48 Z2025 48) 56),Z3372,(R u27 Z480 27)⟩,⟨(R u20 Z847 20),(R u48 Z2332 48),Z3764,(R u20 Z847 20)⟩,⟨(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R (R Z2695 u84 84) u115 115) u120 120),Z4080,(R (R (R Z1477 u89 89) u94 94) u125 125)⟩,⟨Z1777,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z1777,Z1777⟩⟩,⟨⟨Z574,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3443,Z574⟩,⟨Z1035,(R u48 Z2385 48),Z3839,Z1035⟩,⟨Z1500,(R Z2750 u125 125),(R (R Z4126 u51 51) u115 115),Z1500⟩,⟨Z1846,(R Z3100 u122 122),Z1846,Z1846⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u6 Z1915 6),Z3245,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z648 6),(R u106 Z2251 106),Z3593,(R u6 Z648 6)⟩,⟨(R u71 Z1153 71),(R (R u48 Z2459 48) u64 64),Z3881,(R u71 Z1153 71)⟩,⟨(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),(R Z2801 u120 120),Z4165,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨Z421,(R u71 Z1991 71),Z3319,Z421⟩,⟨(R u71 Z727 71),(R Z2302 u61 61),Z3719,(R u71 Z727 71)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2562 u52 52) u58 58),Z4031,(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,⟨(R u106 Z1724 106),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u106 Z1724 106),(R u106 Z1724 106)⟩⟩,⟨⟨Z504,(R u57 Z2076 57),Z3378,Z504⟩,⟨(R u20 Z860 20),(R Z2354 u42 42),Z3803,(R u20 Z860 20)⟩,⟨(R u32 Z1482 32),Z2704,Z4087,(R u32 Z1482 32)⟩,⟨(R (R Z1797 u67 67) u115 115),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64),(R (R Z1797 u67 67) u115 115),(R (R Z1797 u67 67) u115 115)⟩⟩,⟨⟨Z590,(R Z2193 u59 59),Z3510,Z590⟩,⟨Z1043,(R u48 Z2392 48),Z3859,Z1043⟩,⟨(R u32 Z1537 32),(R u56 Z2754 56),Z4131,(R u32 Z1537 32)⟩,⟨Z1850,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1850,Z1850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1874 u5 5),Z3198,(R u65 Z32 65)⟩,⟨Z610,(R Z2219 u105 105),Z3563,Z610⟩,⟨(R u6 Z1067 6),Z2422,Z3864,(R u6 Z1067 6)⟩,⟨(R u27 Z1545 27),(R u56 Z2764 56),Z4148,(R u27 Z1545 27)⟩⟩,⟨⟨(R u71 Z313 71),(R u70 Z1940 70),(R Z3258 u125 125),(R u71 Z313 71)⟩,⟨(R u70 Z668 70),(R u106 Z2263 106),Z3616,(R u70 Z668 70)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u57 Z2496 57),Z3886,(R u57 (R u27 Z1229 27) 57)⟩,⟨(R u1 Z1656 1),(R u56 Z2808 56),(R u1 Z1656 1),(R u1 Z1656 1)⟩⟩,⟨⟨(R u106 Z454 106),(R u71 Z2002 71),Z3328,(R u106 Z454 106)⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z2323 u105 105) u125 125),Z3756,(R u48 (R u32 Z755 32) 48)⟩,⟨Z1428,(R Z2588 u122 122),Z4056,Z1428⟩,⟨(R Z1742 u66 66),(R u57 Z2928 57),(R Z1742 u66 66),(R Z1742 u66 66)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u106 Z2154 106),Z3412,(R (R Z526 u67 67) u91 91)⟩,⟨Z1004,Z2365,Z3828,Z1004⟩,⟨Z1488,Z2733,(R (R Z4107 u51 51) u115 115),Z1488⟩,⟨(R Z1822 u52 52),Z3087,(R Z1822 u52 52),(R Z1822 u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1889,(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z622,(R u48 Z2228 48),Z3570,Z622⟩,⟨Z1110,(R Z2430 u112 112),Z3874,Z1110⟩,⟨Z1576,Z2785,(R (R Z4153 u51 51) u115 115),Z1576⟩⟩,⟨⟨(R u1 Z373 1),(R u70 Z1949 70),(R Z3263 u125 125),(R u1 Z373 1)⟩,⟨(R u7 Z691 7),(R Z2274 u112 112),Z3620,(R u7 Z691 7)⟩,⟨(R (R Z1292 u28 28) u58 58),(R u121 Z2519 121),Z4022,(R (R Z1292 u28 28) u58 58)⟩,⟨(R u65 Z1676 65),(R Z2832 u51 51),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨(R u106 Z466 106),Z2011,Z3339,(R u106 Z466 106)⟩,⟨(R u1 Z804 1),(R (R Z2328 u105 105) u125 125),Z3761,(R u1 Z804 1)⟩,⟨Z1468,(R (R Z2593 u82 82) u122 122),Z4061,Z1468⟩,⟨(R (R Z1769 u3 3) u51 51),(R u121 Z3026 121),(R (R Z1769 u3 3) u51 51),(R (R Z1769 u3 3) u51 51)⟩⟩,⟨⟨Z555,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3434,Z555⟩,⟨(R Z1027 u5 5),Z2382,Z3833,(R Z1027 u5 5)⟩,⟨(R u32 Z1494 32),Z2745,Z4112,(R u32 Z1494 32)⟩,⟨Z1837,Z3097,Z1837,Z1837⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1900 u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z277 70)⟩,⟨(R u6 Z635 6),(R u48 Z2240 48),Z3578,(R u6 Z635 6)⟩,⟨(R u71 Z1144 71),(R u48 Z2440 48),Z3878,(R u71 Z1144 71)⟩,⟨(R Z1584 u96 96),Z2796,Z4159,(R Z1584 u96 96)⟩⟩,⟨⟨(R u65 Z399 65),(R u7 Z1971 7),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u65 Z399 65)⟩,⟨Z709,(R Z2297 u61 61),Z3661,Z709⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u121 Z2532 121),Z4027,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩,⟨(R Z1687 u105 105),(R (R Z2854 u115 115) u120 120),(R Z1687 u105 105),(R Z1687 u105 105)⟩⟩,⟨⟨(R u27 Z484 27),(R u56 (R u48 Z2028 48) 56),Z3373,(R u27 Z484 27)⟩,⟨Z854,(R u48 Z2333 48),Z3776,Z854⟩,⟨(R (R Z1478 u94 94) u125 125),(R (R (R Z2696 u84 84) u115 115) u120 120),Z4083,(R (R Z1478 u94 94) u125 125)⟩,⟨Z1783,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z1783,Z1783⟩⟩,⟨⟨Z577,(R (R u106 Z2169 106) u122 122),Z3445,Z577⟩,⟨Z1037,(R u48 Z2386 48),Z3840,Z1037⟩,⟨Z1534,(R Z2751 u125 125),Z4127,Z1534⟩,⟨Z1847,(R Z3101 u122 122),Z1847,Z1847⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u6 Z1923 6),Z3247,(R u7 Z295 7)⟩,⟨(R u6 Z651 6),(R u106 Z2252 106),Z3596,(R u6 Z651 6)⟩,⟨(R u71 Z1156 71),(R (R u48 Z2460 48) u64 64),Z3882,(R u71 Z1156 71)⟩,⟨(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2802 u120 120),Z4166,(R (R u32 (R Z1610 u28 28) 32) u64 64)⟩⟩,⟨⟨Z424,(R u71 Z1993 71),Z3320,Z424⟩,⟨(R u71 Z729 71),Z2304,Z3722,(R u71 Z729 71)⟩,⟨Z1417,(R (R Z2563 u52 52) u58 58),Z4049,Z1417⟩,⟨(R u106 Z1727 106),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),(R u106 Z1727 106),(R u106 Z1727 106)⟩⟩,⟨⟨Z507,(R u57 Z2078 57),Z3384,Z507⟩,⟨Z863,(R u106 Z2360 106),Z3823,Z863⟩,⟨(R u32 Z1483 32),Z2707,Z4088,(R u32 Z1483 32)⟩,⟨(R (R Z1798 u67 67) u115 115),Z3083,(R (R Z1798 u67 67) u115 115),(R (R Z1798 u67 67) u115 115)⟩⟩,⟨⟨Z596,(R Z2195 u59 59),Z3512,Z596⟩,⟨Z1045,Z2394,Z3860,Z1045⟩,⟨(R u32 Z1538 32),(R u56 Z2755 56),(R (R Z4134 u51 51) u115 115),(R u32 Z1538 32)⟩,⟨Z1851,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1851,Z1851⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1881,(R (R Z3205 u122 122) u125 125),(R u65 Z33 65)⟩,⟨Z612,(R Z2220 u105 105),Z3564,Z612⟩,⟨(R u6 Z1074 6),Z2424,Z3866,(R u6 Z1074 6)⟩,⟨(R u27 Z1546 27),(R u56 Z2766 56),Z4150,(R u27 Z1546 27)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u70 Z1941 70),(R Z3259 u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z677 70),(R u106 Z2264 106),Z3617,(R u70 Z677 70)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u57 Z2497 57),Z4016,(R u57 (R u27 Z1231 27) 57)⟩,⟨(R u1 Z1659 1),(R u56 Z2809 56),(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩,⟨⟨(R u106 Z457 106),(R u71 Z2003 71),Z3333,(R u106 Z457 106)⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z2325 u105 105) u125 125),Z3758,(R u48 (R u32 Z758 32) 48)⟩,⟨(R Z1450 u61 61),(R (R Z2589 u82 82) u122 122),(R (R Z4057 u51 51) u115 115),(R Z1450 u61 61)⟩,⟨Z1746,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z1746,Z1746⟩⟩,⟨⟨Z527,(R u106 Z2156 106),Z3415,Z527⟩,⟨Z1013,(R u106 Z2372 106),Z3829,Z1013⟩,⟨Z1490,Z2736,Z4108,Z1490⟩,⟨(R Z1825 u52 52),Z3088,(R Z1825 u52 52),(R Z1825 u52 52)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1890,Z3211,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨Z625,(R u48 Z2229 48),Z3572,Z625⟩,⟨(R u7 Z1124 7),(R Z2432 u112 112),Z3875,(R u7 Z1124 7)⟩,⟨(R (R Z1581 u91 91) u96 96),Z2786,(R (R Z4155 u51 51) u115 115),(R (R Z1581 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z377 1),(R u70 Z1950 70),Z3291,(R u1 Z377 1)⟩,⟨(R u7 Z694 7),Z2276,Z3651,(R u7 Z694 7)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u121 Z2522 121),Z4023,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩,⟨(R u65 Z1679 65),Z2846,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R Z468 u66 66),(R u48 Z2013 48),Z3341,(R Z468 u66 66)⟩,⟨(R u1 Z808 1),Z2329,Z3762,(R u1 Z808 1)⟩,⟨(R (R Z1475 u89 89) u94 94),Z2687,Z4062,(R (R Z1475 u89 89) u94 94)⟩,⟨Z1773,(R u121 Z3028 121),Z1773,Z1773⟩⟩,⟨⟨Z567,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3437,Z567⟩,⟨Z1032,(R u48 Z2383 48),Z3835,Z1032⟩,⟨(R u32 Z1496 32),(R Z2747 u125 125),Z4123,(R u32 Z1496 32)⟩,⟨Z1839,Z3098,Z1839,Z1839⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1901 u69 69),Z3242,(R u70 Z278 70)⟩,⟨(R u6 Z638 6),(R u48 Z2241 48),Z3589,(R u6 Z638 6)⟩,⟨(R u71 Z1150 71),(R (R u48 Z2456 48) u64 64),Z3879,(R u71 Z1150 71)⟩,⟨(R (R Z1585 u91 91) u96 96),Z2797,Z4160,(R (R Z1585 u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z405 65),(R u7 Z1974 7),Z3317,(R u65 Z405 65)⟩,⟨(R u71 Z723 71),(R Z2299 u61 61),Z3716,(R u71 Z723 71)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2537 u115 115),Z4029,(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,⟨Z1693,(R (R Z2855 u115 115) u120 120),Z1693,Z1693⟩⟩,⟨⟨(R u27 Z490 27),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3375,(R u27 Z490 27)⟩,⟨(R u20 Z856 20),(R u48 Z2343 48),Z3778,(R u20 Z856 20)⟩,⟨(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R (R Z2698 u84 84) u115 115) u120 120),(R (R Z4084 u51 51) u115 115),(R (R (R Z1479 u89 89) u94 94) u125 125)⟩,⟨(R (R Z1795 u67 67) u115 115),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),(R (R Z1795 u67 67) u115 115),(R (R Z1795 u67 67) u115 115)⟩⟩,⟨⟨Z579,Z2170,Z3446,Z579⟩,⟨Z1039,(R u48 Z2388 48),Z3854,Z1039⟩,⟨(R u32 (R u27 Z1535 27) 32),(R Z2752 u125 125),Z4129,(R u32 (R u27 Z1535 27) 32)⟩,⟨Z1848,(R Z3102 u122 122),Z1848,Z1848⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u6 Z1925 6),Z3255,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z653 6),(R u106 Z2253 106),Z3613,(R u6 Z653 6)⟩,⟨(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R (R u48 Z2461 48) u64 64),Z3883,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),(R Z2803 u120 120),Z4167,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨Z427,(R u71 Z1997 71),Z3321,Z427⟩,⟨(R u71 Z732 71),Z2306,Z3733,(R u71 Z732 71)⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),Z2570,Z4051,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩,⟨(R u106 Z1730 106),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R u106 Z1730 106),(R u106 Z1730 106)⟩⟩,⟨⟨Z513,(R u57 Z2080 57),Z3385,Z513⟩,⟨(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115),(R u106 Z2361 106),Z3825,(R (R (R (R Z949 u67 67) u84 84) u91 91) u115 115)⟩,⟨(R u32 Z1484 32),(R Z2722 u61 61),Z4089,(R u32 Z1484 32)⟩,⟨Z1799,Z3084,Z1799,Z1799⟩⟩,⟨⟨Z599,Z2215,Z3517,Z599⟩,⟨Z1048,Z2419,Z3861,Z1048⟩,⟨(R u32 (R u27 Z1539 27) 32),(R u56 Z2756 56),Z4137,(R u32 (R u27 Z1539 27) 32)⟩,⟨Z1860,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1860,Z1860⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2398605 ok2398605)
