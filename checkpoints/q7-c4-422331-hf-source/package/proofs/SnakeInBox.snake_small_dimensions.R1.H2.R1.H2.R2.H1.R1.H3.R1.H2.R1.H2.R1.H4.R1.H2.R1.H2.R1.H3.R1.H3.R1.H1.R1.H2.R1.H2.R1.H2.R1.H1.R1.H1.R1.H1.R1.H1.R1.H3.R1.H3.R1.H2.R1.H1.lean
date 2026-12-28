import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1187880) (lf 286725) (lf 286725)) (lf 129754184655018) (lf 47834326425623) (lf 25233924184)) (node (node (lf 1695903) (lf 128656283091016) (lf 1695903) (lf 1695903)) (lf 12752216234) (lf 1135028616763637916) (lf 3260685)) (node (lf 50029859676187) (lf 8412634141899923931268) (lf 129757943210210) (lf 3457353)) (node (lf 3422855203) (lf 7315497035) (lf 15906676909) (lf 3383707))) (node (node (node (lf 73733) (lf 2064401) (lf 73733) (lf 73733)) (lf 12819226795) (lf 8120901719) (lf 140754468831452)) (node (node (lf 5570207763) (lf 139652607492186) (lf 5570207763) (lf 5570207763)) (lf 516143) (lf 122610245099727) (lf 3424537)) (node (lf 981871590655615122) (lf 127008023044291) (lf 9076870068535266394278) (lf 3424599)) (node (lf 88255274378863047984037892) (lf 8707854109071898132676) (lf 13503584176538181550126) (lf 12080685108))) (node (node (node (lf 1122313) (lf 12080021544) (lf 1122313) (lf 1122313)) (lf 483379) (lf 14564270233) (lf 140204310257855)) (node (lf 10537345173) (lf 1144019321196232862) (lf 6913040483) (lf 3457321)) (node (lf 990879889489084564) (lf 128106595147973) (lf 1925227) (lf 3424613)) (node (lf 1333091880732508168) (lf 13893198023) (lf 9372022478413690945710) (lf 2064389))) (node (node (node (lf 1417373) (lf 126455917625396) (lf 1417373) (lf 1417373)) (lf 4228177943) (lf 122610245001371) (lf 3227907)) (node (lf 963857191877664902) (lf 13624713411) (lf 15504007331) (lf 3424567)) (node (lf 10671579287) (lf 58829979607107) (lf 1071986469458493610) (lf 3482023)) (node (lf 129205167022243) (lf 5839151171) (lf 811091) (lf 14630469639)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422960712) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 12617969311018801217558) (lf 136905775456473)) (node (node (lf 139273) (lf 119861129461846) (lf 139273) (lf 139273)) (lf 104466155389082) (lf 8523604059) (lf 3211535)) (node (lf 10404224882845128286226) (lf 47834058006599) (lf 1892455) (lf 3342667)) (node (lf 87650737709102135901454371) (lf 6241755205) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 1122437) (lf 10200875032) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 8120901705) (lf 140754468831452)) (node (node (lf 10134659219) (lf 16913301604) (lf 10134659219) (lf 10134659219)) (lf 8523341855) (lf 140202699612319) (lf 3195163)) (node (lf 4093878299) (lf 8486466157489772093574) (lf 9076870067985174806694) (lf 3227993)) (node (lf 3154452519) (lf 6376005711) (lf 16040943791) (lf 13422862408))) (node (node (node (lf 900799099506311300) (lf 14630469672) (lf 900799099506311300) (lf 900799099506311300)) (lf 3959840787) (lf 1794139) (lf 1153061708849987774)) (node (lf 1237015) (lf 175926021685296) (lf 7181492323) (lf 3506479)) (node (lf 4228128799) (lf 128107132035269) (lf 61030076801067) (lf 3408231)) (node (lf 58827831894059) (lf 16040714439) (lf 16040927409) (lf 1187847))) (node (node (node (lf 253969) (lf 139650057355316) (lf 253969) (lf 253969)) (lf 170428463366166) (lf 122060489179290) (lf 3350935)) (node (lf 10330573015638421454868) (lf 15235375299) (lf 1876069) (lf 3391803)) (node (lf 14966579351) (lf 129206509478091) (lf 59930565189709) (lf 3252619)) (node (lf 1053944578930204834) (lf 12470404365078690807826) (lf 2023651) (lf 15435874311)))) (node (node (node (node (lf 1204359) (lf 14630920282) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 122609976533143) (lf 141303956185273)) (node (node (lf 1187977) (lf 136353804124246) (lf 1187977) (lf 1187977)) (lf 33539064504349) (lf 6376054815) (lf 3178773)) (node (lf 102814874558611) (lf 56630687948871) (lf 1612345298024710182) (lf 3211601)) (node (lf 124256223805603) (lf 14027432139) (lf 61030076833871) (lf 1187845))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 3288703017) (lf 12691900403601495359512) (lf 210015244632126)) (node (node (lf 1220629) (lf 16913317990) (lf 1220629) (lf 1220629)) (lf 8523341855) (lf 1144036915530023070) (lf 3490077)) (node (lf 6241624093) (lf 48933703852103) (lf 16712016103) (lf 3318163)) (node (lf 6912598055) (lf 7449731147) (lf 17114718415) (lf 14630821978))) (node (node (node (lf 368669) (lf 16643981352) (lf 368669) (lf 368669)) (lf 1387137825643986964) (lf 12765570287955625001034) (lf 17249067261)) (node (lf 47830836387863) (lf 175925887369248) (lf 7181459491) (lf 3309873)) (node (lf 6375596059) (lf 7969930299079227113608) (lf 131407546245291) (lf 3539303)) (node (lf 102816082665643) (lf 5436465229) (lf 17248886961) (lf 10201653272))) (node (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16644513944) (lf 1567303803656044572) (lf 3514795)) (node (lf 84122774184073) (lf 55530505183301) (lf 1603336999258325028) (lf 3408193)) (node (lf 2214830105) (lf 120410416439491) (lf 16980484331) (lf 3449251)) (node (lf 3020251173) (lf 14832672917) (lf 16712130775) (lf 16644104312)))) (node (node (node (node (lf 1597587) (lf 15436226662) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 1108004270018969750) (lf 1153058410315186360)) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (lf 516155) (lf 69825364451415) (lf 3211543)) (node (lf 120407194820755) (lf 118211393167559) (lf 128108608643239) (lf 3195219)) (node (lf 29140078370853) (lf 14027432133) (lf 69826438291535) (lf 10201636888))) (node (node (node (lf 1122439) (lf 128653061865496) (lf 1122439) (lf 1122439)) (lf 434227) (lf 136903762043081) (lf 141304358953151)) (node (node (lf 10182836931262867980292) (lf 139653681234026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 139650796044462) (lf 1585318752055590944) (lf 3178789)) (node (lf 14832345243) (lf 12101460473106039095364) (lf 15638241481) (lf 3514795)) (node (lf 126455515504774) (lf 14027448523) (lf 140203773485263) (lf 15436128358))) (node (node (node (lf 1417361) (lf 109963242962996) (lf 1417361) (lf 1417361)) (lf 12349513876) (lf 12765570287405265141786) (lf 3162371)) (node (lf 84023517438318590189256710) (lf 5570601027) (lf 15369789635) (lf 3473717)) (node (lf 86441664369572614550798358) (lf 8560262142083443753096) (lf 131407411765419) (lf 3342701)) (node (lf 129205167038635) (lf 14027448521) (lf 1071986469257216176) (lf 12080701492))) (node (node (node (lf 1302663) (lf 139650460008506) (lf 1302663) (lf 1302663)) (lf 11584834534455804051482) (lf 139103053766861) (lf 3260681)) (node (lf 7969822186296669536392) (lf 15369543875) (lf 128108474425541) (lf 3195205)) (node (lf 88521290514576) (lf 981897982156300482) (lf 139104127639757) (lf 3187075)) (node (lf 4094009381) (lf 14497120404) (lf 1144050661371723990) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 12080021521) (lf 286739) (lf 286739)) (lf 1433647) (lf 52232641372183) (lf 25233924184)) (node (node (lf 1695919) (lf 136352864600136) (lf 1695919) (lf 1695919)) (lf 12752216218) (lf 1826911) (lf 3293453)) (node (lf 50031738724379) (lf 1630279) (lf 127558718603460) (lf 3490121)) (node (lf 2886000675) (lf 5436448837) (lf 16980484301) (lf 3408255))) (node (node (node (lf 172037) (lf 2064529) (lf 172037) (lf 172037)) (lf 16040452267) (lf 5973401625) (lf 17181941996)) (node (node (lf 1812127763) (lf 126459138850916) (lf 1812127763) (lf 1812127763)) (lf 516127) (lf 140202699612375) (lf 3473689)) (node (lf 981886983818403986) (lf 127008023109831) (lf 8781695141208057757862) (lf 3473751)) (node (lf 1368103) (lf 1695823) (lf 16040943847) (lf 12482723845))) (node (node (node (lf 40134926082057) (lf 12482723880) (lf 40134926082057) (lf 40134926082057)) (lf 417827) (lf 16711884953) (lf 140203773386943)) (node (lf 12147957909) (lf 4228358193) (lf 7181475939) (lf 3522857)) (node (lf 1302559) (lf 119311039013063) (lf 61030211084363) (lf 3457381)) (node (lf 1333091880732491784) (lf 14966972619) (lf 16040960233) (lf 2064517))) (node (node (node (lf 1679517) (lf 128654940913716) (lf 1679517) (lf 1679517)) (lf 170428463464486) (lf 122060556427466) (lf 3260675)) (node (lf 963857191810515078) (lf 15235326147) (lf 15772442819) (lf 3473719)) (node (lf 12819095707) (lf 12175256455500821782594) (lf 1062978719843958954) (lf 3359091)) (node (lf 837765199746654370) (lf 5839151123) (lf 811059) (lf 14630838362)))) (node (node (node (node (lf 1204357) (lf 14362001425) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 12617996333166656798742) (lf 136905775456441)) (node (node (lf 270353) (lf 125358687682646) (lf 270353) (lf 270353)) (lf 4094124085) (lf 6376087583) (lf 3244303)) (node (lf 10404368998033204142098) (lf 56630151028807) (lf 61029808136231) (lf 3457357)) (node (lf 11476983971) (lf 7315497029) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 1220741) (lf 98966247473176) (lf 1220741) (lf 1220741)) (lf 8781505959783715651750) (lf 5973286937) (lf 2089087)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 140202699579599) (lf 3244315)) (node (lf 6241361947) (lf 8486466157489704943750) (lf 15638257893) (lf 3359067)) (node (lf 56628003282983) (lf 7449747535) (lf 17114718439) (lf 14362001413))) (node (node (node (lf 237585) (lf 15301640232) (lf 237585) (lf 237585)) (lf 1482805) (lf 52233044189267) (lf 1153061708313116862)) (node (lf 1677910035) (lf 175926021685280) (lf 6913024067) (lf 3178801)) (node (lf 6375612447) (lf 128107668906181) (lf 13355938164705535475786) (lf 3424615)) (node (lf 58827831861283) (lf 16040845519) (lf 17248919785) (lf 1105937))) (node (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (lf 136901614280857) (lf 1810525) (lf 3416479)) (node (lf 10330573011789929414664) (lf 1017924579749298371) (lf 59930162274341) (lf 3440955)) (node (lf 14966841503) (lf 120410282221763) (lf 59930565189677) (lf 3375481)) (node (lf 1053944579064422562) (lf 14832836805) (lf 2015458) (lf 15436144742)))) (node (node (node (node (lf 1335431) (lf 15301640209) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 1108007568621101254) (lf 141303956054201)) (node (node (lf 1319057) (lf 16913186902) (lf 1319057) (lf 1319057)) (lf 4094074925) (lf 8523604047) (lf 3195157)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 1612349146650951718) (lf 3244369)) (node (lf 29139809902627) (lf 13758980293) (lf 61030076833839) (lf 1089553))) (node (node (node (lf 188423) (lf 119856968712216) (lf 188423) (lf 188423)) (lf 11215841098488869093392) (lf 14564384969) (lf 210015244501054)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 140200551866543) (lf 1144036915261587614) (lf 3522847)) (node (lf 85837127663781805736280084) (lf 44535120453641) (lf 15638257865) (lf 3375457)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 17114718383) (lf 15301640197))) (node (node (node (lf 630813) (lf 2064424) (lf 630813) (lf 630813)) (lf 1387141674136010772) (lf 12765570287955625000986) (lf 17249067257)) (node (lf 5838675991) (lf 1597507) (lf 106993846205060452603936802) (lf 3375413)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 130307900334283) (lf 3391851)) (node (lf 129204361732267) (lf 5436465225) (lf 15638077617) (lf 327687))) (node (node (node (lf 1302673) (lf 128655343566906) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 14832853197) (lf 3547567)) (node (lf 6789122479188201341064) (lf 11953832472922519257092) (lf 13134568224772871192612) (lf 3440961)) (node (lf 2214830105) (lf 129206509461699) (lf 15906726093) (lf 3473785)) (node (lf 3288703013) (lf 14765719748) (lf 17114783975) (lf 2064391)))) (node (node (node (node (lf 1597603) (lf 15704662122) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 1108007568553853078) (lf 1153058410315055288)) (node (node (lf 1543675923) (lf 128657491050586) (lf 1543675923) (lf 1543675923)) (lf 4228341807) (lf 69825364451407) (lf 3227927)) (node (lf 120409073901723) (lf 127007486189767) (lf 135805726957799) (lf 3227987)) (node (lf 55528357437477) (lf 15906513101) (lf 69826438291503) (lf 327685))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 3959857203) (lf 119311441666201) (lf 141304358756543)) (node (node (lf 10268876947) (lf 16913465464) (lf 10268876947) (lf 10268876947)) (lf 139650796044446) (lf 1585318751787155488) (lf 3227943)) (node (lf 10805813397) (lf 12101460469257547055112) (lf 136904835899593) (lf 3309923)) (node (lf 26940786663461) (lf 14027448519) (lf 140203773485231) (lf 15704563818))) (node (node (node (lf 1679505) (lf 117659824472116) (lf 1679505) (lf 1679505)) (lf 1482900) (lf 122610379350219) (lf 3187075)) (node (lf 118207768879251) (lf 5033746499) (lf 15369789603) (lf 3522869)) (node (lf 10805829787) (lf 1663051) (lf 129207851638955) (lf 3244399)) (node (lf 102816082649251) (lf 14027432137) (lf 1153052362329948336) (lf 12483354682))) (node (node (node (lf 1433735) (lf 117661166649416) (lf 1433735) (lf 1433735)) (lf 11584825526706189451290) (lf 139103053766813) (lf 3178765)) (node (lf 7969822190145161576584) (lf 13758963909) (lf 130307497681093) (lf 3227973)) (node (lf 88521290481808) (lf 1053955576194228418) (lf 139104127639725) (lf 3219847)) (node (lf 7315365933) (lf 14765555860) (lf 2039929) (lf 10200743953))))) (node (node (node (node (node (lf 548883) (lf 12080783412) (lf 548883) (lf 548883)) (lf 3288719403) (lf 12617996333166656897094) (lf 25233924184)) (node (node (lf 927837191354318982) (lf 16913072200) (lf 927837191354318982) (lf 927837191354318982)) (lf 104466155389082) (lf 6376087639) (lf 3326221)) (node (lf 50031738740763) (lf 47833655337027) (lf 129757741859012) (lf 3244363)) (node (lf 3422871587) (lf 6241787981) (lf 16980484269) (lf 3441023))) (node (node (node (lf 303109) (lf 17046683665) (lf 303109) (lf 303109)) (lf 12819226791) (lf 66526426882121) (lf 17181941980)) (node (node (lf 3422740499) (lf 128658162139236) (lf 3422740499) (lf 3422740499)) (lf 1040447) (lf 122610245099679) (lf 3490073)) (node (lf 1286173) (lf 7896134315035445444742) (lf 9076843046387410583718) (lf 3490135)) (node (lf 2751782947) (lf 5436465227) (lf 17114718443) (lf 12483338298))) (node (node (node (lf 79790579942186610048679940) (lf 13422362664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 417811) (lf 136903761928345) (lf 1153061708850118878)) (node (lf 12147990677) (lf 4228358177) (lf 6778806339) (lf 3162411)) (node (lf 2214846491) (lf 128107668906183) (lf 61030211084331) (lf 3539301)) (node (lf 1400875) (lf 16040714443) (lf 17248936173) (lf 17046683653))) (node (node (node (lf 1679533) (lf 136351522422836) (lf 1679533) (lf 1679533)) (lf 170428463464470) (lf 122060556427418) (lf 3293443)) (node (lf 1253401) (lf 13624729795) (lf 15772442787) (lf 3506487)) (node (lf 14966579355) (lf 12175328513094859710530) (lf 1071985919098699946) (lf 3391859)) (node (lf 1053937981860438178) (lf 6107586627) (lf 679987) (lf 15301640199)))) (node (node (node (node (lf 1335429) (lf 14362484822) (lf 1335429) (lf 1335429)) (lf 3154468903) (lf 122610110881991) (lf 136905775325369)) (node (node (lf 401425) (lf 126458199326806) (lf 401425) (lf 401425)) (lf 4094124061) (lf 6376054863) (lf 3293455)) (node (lf 102815008792731) (lf 56630687899719) (lf 1612349146651181126) (lf 3490125)) (node (lf 15235080355) (lf 7315628109) (lf 1957999) (lf 1105925))) (node (node (node (lf 1613957) (lf 102264782405656) (lf 1613957) (lf 1613957)) (lf 1450033) (lf 8120901657) (lf 69826438225983)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 69823216705583) (lf 140202699579551) (lf 3277083)) (node (lf 4093878293) (lf 1646665) (lf 136904835916005) (lf 3391835)) (node (lf 6912548903) (lf 5302214727) (lf 16040911055) (lf 14362386518))) (node (node (node (lf 368657) (lf 15435874344) (lf 368657) (lf 368657)) (lf 1387141674136125476) (lf 52232909905947) (lf 1148553160883421374)) (node (lf 47830433718291) (lf 1441185969645944864) (lf 6913024035) (lf 3211569)) (node (lf 2080595991) (lf 128106595131529) (lf 13355938164155175485482) (lf 3457383)) (node (lf 10994736874783114616866) (lf 8781650092566125297862) (lf 17248919729) (lf 1187975))) (node (node (node (lf 647185) (lf 117660227125306) (lf 647185) (lf 647185)) (lf 12416614552) (lf 6241869901) (lf 3449251)) (node (lf 10330573015638421454856) (lf 1613893) (lf 1603340847750594628) (lf 3350935)) (node (lf 1318945) (lf 129206375243971) (lf 1639370194860736556) (lf 3408249)) (node (lf 1417261) (lf 14832836757) (lf 17114800375) (lf 15704580202)))) (node (node (node (node (lf 1597575) (lf 15302008932) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 999917878962077846) (lf 136904835801273)) (node (node (lf 1450129) (lf 139652339056726) (lf 1450129) (lf 1450129)) (lf 4094074909) (lf 8523603999) (lf 3227925)) (node (lf 120409073885339) (lf 113812943986883) (lf 131407277777123) (lf 3342673)) (node (lf 55528088969251) (lf 14832738507) (lf 69826438324303) (lf 1187973))) (node (node (node (lf 319495) (lf 125354526933016) (lf 319495) (lf 319495)) (lf 11879702701) (lf 16711885015) (lf 1720444884026638398)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 140200551866527) (lf 1585318752055656528) (lf 3359011)) (node (lf 10805813403) (lf 48933703852101) (lf 136904835915977) (lf 3440993)) (node (lf 127005338427555) (lf 7449731143) (lf 140203773485287) (lf 15301910628))) (node (node (node (lf 9887797121271134814212) (lf 17046683688) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1507509) (lf 12765570287955624935450) (lf 17249050873)) (node (lf 5838659603) (lf 4765294659) (lf 15504023779) (lf 3391797)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 130307900334251) (lf 3457387)) (node (lf 102815948431523) (lf 5436448841) (lf 1153052362330144976) (lf 1105960))) (node (node (node (lf 1433745) (lf 136351925076026) (lf 1433745) (lf 1433745)) (lf 34638576115739) (lf 16980353243) (lf 3383707)) (node (lf 7969714099905612644488) (lf 13490495683) (lf 1603340847750348836) (lf 3522881)) (node (lf 270365) (lf 129207314800843) (lf 15906726061) (lf 3506553)) (node (lf 4094042157) (lf 120960776175764) (lf 17114783959) (lf 2064519)))) (node (node (node (node (lf 873787397950718084) (lf 16643981329) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 1777753) (lf 1121531562716496056)) (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (lf 4228341791) (lf 69825364451359) (lf 3375385)) (node (lf 120409073868947) (lf 127008023060679) (lf 128108608413863) (lf 3359063)) (node (lf 55528894308389) (lf 14832738501) (lf 13503516619794991923246) (lf 1089576))) (node (node (node (lf 1368199) (lf 16912678936) (lf 1368199) (lf 1368199)) (lf 3557187619) (lf 136903762043033) (lf 140204310388959)) (node (node (lf 10537312403) (lf 139654620758136) (lf 10537312403) (lf 10537312403)) (lf 1144019321196232862) (lf 1585317652275527712) (lf 3375401)) (node (lf 14832378013) (lf 12101460473106039095304) (lf 16712016073) (lf 3375461)) (node (lf 1333091880732508196) (lf 14966989007) (lf 140203773452495) (lf 16643981317))) (node (node (node (lf 1286277) (lf 119858847760436) (lf 1286277) (lf 1286277)) (lf 4228276247) (lf 122610379350171) (lf 3195139)) (node (lf 118208171548823) (lf 6644359235) (lf 15772475619) (lf 3359031)) (node (lf 12819112095) (lf 58829979623499) (lf 1071986469458690250) (lf 3285391)) (node (lf 129204361715875) (lf 941365585509941392) (lf 1153052362061512880) (lf 13422878792))) (node (node (node (lf 1695879) (lf 119860189937736) (lf 1695879) (lf 1695879)) (lf 11584834533905444192282) (lf 16980353229) (lf 3195149)) (node (lf 7969822190145161560200) (lf 15369576645) (lf 130307766132933) (lf 3227975)) (node (lf 2617548835) (lf 5436448843) (lf 16980484325) (lf 3416479)) (node (lf 11879686315) (lf 1761367) (lf 25233924184) (lf 10201735192))))) (node (node (node (node (node (lf 548899) (lf 12483436602) (lf 548899) (lf 548899)) (lf 3288719399) (lf 12617996333166656897046) (lf 141303956300009)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 12550750362) (lf 6376087631) (lf 3162383)) (node (lf 50031738707987) (lf 56629748359235) (lf 129757943210180) (lf 3260747)) (node (lf 6644129827) (lf 7315529805) (lf 139104127590605) (lf 3473791))) (node (node (node (lf 565253) (lf 17046839422) (lf 565253) (lf 565253)) (lf 16040452263) (lf 48934106505241) (lf 16980476124)) (node (node (lf 5570224147) (lf 136354743648356) (lf 5570224147) (lf 5570224147)) (lf 8523341871) (lf 140202699612367) (lf 3522841)) (node (lf 2214830107) (lf 8486430125394151096454) (lf 9076870068535266164902) (lf 3539287)) (node (lf 56627600613411) (lf 5436465223) (lf 16040943823) (lf 13422362629))) (node (node (node (lf 684626317392527492) (lf 14362001448) (lf 684626317392527492) (lf 684626317392527492)) (lf 3959840803) (lf 1117012018962432152) (lf 1153061708850118846)) (node (lf 6641530511650192507012) (lf 4228259873) (lf 6778806307) (lf 3260715)) (node (lf 2214846487) (lf 119311039013061) (lf 59930564976683) (lf 3359079)) (node (lf 58827831877675) (lf 14966972615) (lf 17248936169) (lf 17046741118))) (node (node (node (lf 918828892453732484) (lf 16912908340) (lf 918828892453732484) (lf 918828892453732484)) (lf 170427658059798) (lf 120960977551514) (lf 3326211)) (node (lf 18143619768341) (lf 15235342531) (lf 8634112179769926238370) (lf 3522871)) (node (lf 12819095703) (lf 120410416455883) (lf 1941613) (lf 3424627)) (node (lf 1053944579064430763) (lf 6107586579) (lf 203416228479026) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 14630469649) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 135804250415255) (lf 141303956185305)) (node (node (lf 663569) (lf 128657222615126) (lf 663569) (lf 663569)) (lf 33539064504365) (lf 8523604055) (lf 3326223)) (node (lf 120407194837147) (lf 56630687883331) (lf 1612349146651181094) (lf 3178833)) (node (lf 15235113123) (lf 100344827939109294114947140) (lf 69826438324327) (lf 1089543))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 66526426767385) (lf 210015244632158)) (node (node (lf 84672462880915) (lf 136354877866086) (lf 84672462880915) (lf 84672462880915)) (lf 8523341871) (lf 1004422578034032798) (lf 3440925)) (node (lf 6241361941) (lf 40136939708425) (lf 128108608659657) (lf 3277149)) (node (lf 6912532515) (lf 6375989323) (lf 16040911023) (lf 14630469637))) (node (node (node (lf 630801) (lf 15704342568) (lf 630801) (lf 630801)) (lf 1387141674136125460) (lf 50033349713947) (lf 141304359002361)) (node (lf 2080579607) (lf 175926021586976) (lf 7181459523) (lf 3244337)) (node (lf 4228112411) (lf 8560262142083443769540) (lf 131407546245323) (lf 3506535)) (node (lf 96218878664867) (lf 1712209) (lf 17248886993) (lf 10200743943))) (node (node (node (lf 647215) (lf 125356808634426) (lf 647215) (lf 647215)) (lf 16644513972) (lf 6241869853) (lf 3482023)) (node (lf 10330573015638421438472) (lf 55530236715075) (lf 1603340847750594596) (lf 3375425)) (node (lf 270367) (lf 129207314784459) (lf 15906726117) (lf 3424633)) (node (lf 3288703019) (lf 14564237461) (lf 16712130791) (lf 16643981319)))) (node (node (node (node (lf 1335443) (lf 15435874321) (lf 1335443) (lf 1335443)) (lf 91277957943850287122169894) (lf 1108007568621101206) (lf 1153058410315186392)) (node (node (lf 1712273) (lf 125358956118106) (lf 1712273) (lf 1712273)) (lf 1564735) (lf 52232909938767) (lf 3277077)) (node (lf 102815008776339) (lf 127007083520195) (lf 128108608643271) (lf 3162451)) (node (lf 55528894275619) (lf 15906480331) (lf 69826438324271) (lf 10200743941))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 97318457409680) (lf 14564384921) (lf 141304358953183)) (node (node (lf 10182728842672787832836) (lf 16913350762) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 105015844126878) (lf 1585318752055656480) (lf 3457315)) (node (lf 10537361557) (lf 44535120437257) (lf 16712016101) (lf 3490145)) (node (lf 95668720124038) (lf 7449862223) (lf 131407411994799) (lf 15435874309))) (node (node (node (lf 1286289) (lf 102266661453876) (lf 1286289) (lf 1286289)) (lf 12349513876) (lf 12765561280206010400794) (lf 141304291885304)) (node (lf 5838725143) (lf 5033730115) (lf 15772459235) (lf 3424565)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 131407411962059) (lf 3195245)) (node (lf 129204227498147) (lf 12396576851988690042896) (lf 1153052362330144944) (lf 12080021511))) (node (node (node (lf 1695889) (lf 16912957498) (lf 1695889) (lf 1695889)) (lf 11584834534455804051498) (lf 14832853149) (lf 3211529)) (node (lf 7969822190145161576596) (lf 13758931139) (lf 130307766132963) (lf 3547567)) (node (lf 270361) (lf 129207314768067) (lf 139104127639781) (lf 3539321)) (node (lf 7315267629) (lf 14765719700) (lf 16577781975) (lf 17046683655)))) (node (node (node (node (lf 1089541) (lf 16644186232) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 5973401673) (lf 141304224653533)) (node (node (lf 3422724115) (lf 16913219674) (lf 3422724115) (lf 3422724115)) (lf 8523341883) (lf 69825364418591) (lf 3408153)) (node (lf 837756402579759250) (lf 127007486173379) (lf 9076870068535266394310) (lf 3408215)) (node (lf 55528894341157) (lf 15906480325) (lf 13503584176538449985582) (lf 12080021509))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 3557187603) (lf 16711885001) (lf 140204310388927)) (node (node (lf 12147925139) (lf 17047715966) (lf 12147925139) (lf 12147925139)) (lf 139650795946142) (lf 1859683) (lf 3408169)) (node (lf 14832345237) (lf 12101460473106039078920) (lf 1117020816129425608) (lf 3391845)) (node (lf 1333088032240467976) (lf 16040730831) (lf 140203773452463) (lf 16644087928))) (node (node (node (lf 1417349) (lf 125356405981236) (lf 1417349) (lf 1417349)) (lf 3422871575) (lf 121510733373595) (lf 3219847)) (node (lf 711652314142883974) (lf 13356277955) (lf 15504007363) (lf 3408183)) (node (lf 14966595743) (lf 58829979639883) (lf 1071986469458690218) (lf 3309935)) (node (lf 129205167055019) (lf 6107619411) (lf 1153051262549885104) (lf 14362402902))) (node (node (node (lf 1433759) (lf 126457259802696) (lf 1433759) (lf 1433759)) (lf 105015911211163) (lf 16980353181) (lf 3244301)) (node (lf 1269787) (lf 15369609413) (lf 1062977070778040516) (lf 3342663)) (node (lf 2885984291) (lf 5167996997) (lf 15906676941) (lf 3359103)) (node (lf 15906218155) (lf 52232641470487) (lf 3080313) (lf 327697))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ac3fe869f13b2203406989d7139d27661b1866b13a2207c4ea880504d61ff4400869f083a10e44048177008603bc4ebc0b104b527560ce880093a7090413249d1883a0d8c33589cb8eda1812352c58f0a1d19c613181bb05910d8e400819d100a0d8c49d87fc86c720040ce880504b60d8c40f841d1396180c3ba86710d4a02c406989cf883a05dc07449cd853209924e5c80d086e13ac1b182709233159c313469d835a1442275c801033a0954402436390020674402873f06c613ac12a46138dba1e0434e44eb9036130c309861509da0ebe04b80950ace177a1b1c363087e20221b1c435101a13ac400819d100a06543a9881b098613a420e87c90f22025c04a82f105de110c3fe804304aa184c30a85dd13461634069817701da1a7433a86dd0e3a24642f282450a96101c00483af090a0d8c333491984ce09940d682a510322464413417182e202d4074465d8ef61972384c17705a119f60ba86698cfa01c21b1c3630cd21c224e4c1f903e60b424e3c475095d271611c82649387163c48f49c182de0a8c16749bf816a093a4dec177097526ee14582ca93730fb412d49b784760a2c1264919812e025432889188cf719ec02a465b8a1a206232cc65b0cb126d61868404936701c42ce868d0e621d7a4d8c6250c4611fc2c149af8982130c45785a3116926b633a877f11a126ae1cd839909fd26a62d789a7836a14824cdc3231335269600d83210a3e14942d781b69347016402d80970b16177a23dc04301dd0d0e20b8343083511e623d8478934310dc20c46db8a66148235ec6db0d7a17fa4cfc785133b256c2fe47018ec21c024cdc5ad0a3d263626a85029277030c12d491f854a18c230dc26b0c351eae13586188d7f1ef43d5866f0f2e26343cf802500461e6c11c82510daa19ac35f891f0886185c2f785ed0f6e1f140d682a51275252e2d28902923f0094010894a8f571ef448f87aa933319d43bf897c923f26343cf8025004608e412886d30cea1dfc48f8997891e264a487c23904a11eae3de890f0f5526563c0873c921f26343cf80c9004a008c11c82510da619d43bf85f1121e120c48f8993854a18ca490c30d091e25f449084048e431dc439049918f021c724c7c4430c39252e4a581be931b19bc12b8796931713244c3c30d0a1925b626b85ea929311d43134917875225b23d3c3f104b51af633987768cdf19bc3de86bd0046008430087750ce21a944c3468f80e219a4347466f81a619ba360c3df090a114a351c7b713021eca337c7ab086a1eac35e80c900460084360866f0d46261a360c5f108320c0c01380210d821c0419d87a7122e25224c4c5990c5d261e0bb80ee8d7b034c35e495f8afe019a4abc95f0eed1af635e8956930b18cc4c1c77f0cea25863b585fe92bf06fc361c6730d852536498873c8d7b1eac2f887910f1a1af44a68297054a1f143248647095a12ac2d98084929b25344b087c4929b1074064894d12bd1af63d580c90d7a0a9448f46bd8d7a247e32987c48d7b17c435e891f0f6d1af62f8879b035a1af24c0c027004a24924b3c57d0c45160e2c1896692ff1304286497d891e18ca4bdc4ab12f316f4322493d804a008c49e4977863a147a4bac62f12621cca4b9c225010925c6336873492df14c430b496d875618ba4a4c025004225224b5c77d0da925a63be873e92cf161403349658eea258e39c86a492c310b43de85f5083a185c215853d0f4d257e2f886bd921e120c319802500421dfc33a86bd1291257617e8502923f10ac48f495b8cda1dba4acc76f0ee21bca4a6c5f1129a185a48bc9170f6e06b43cd4957885a1ef24aac633076e18c24a9c5f1121d2546038810b0d12253e3bd86a8929b1e6c4a5c1ad0a621eda4a4c1bf0f35251e33786c0928b188c23e847f1287162403349418b56191a49fc9310da524f611d825092770094011823904a2098c49cc8d70da524de2448632926b120c20b492392461b02499c6730db51b663a186d892631e043bf492f92261daa496c4f1125723f430149298946106a493c30b0a19249626084f092471d843b946bb8ed21aea381c6710e05248639087710f091bf63b486fc923b17dc48e449787be125c1888404923f1e9c48ec31d123710cc20c49198b56177247dc8fb0da9245e2fb831d08721062363c75d0d8d245611c81ad04a2144436989138f021d1a488c4c109dd095e061826b04ad243e21a841681cf08e43bf87850cea19b436986ef0dc2093c16580e704c924362818501073e1604033490587922412485c1e10ac924262d18564920f17bc2f5490584520212481c5ed0ca61912480c2b305050a160e8828491ff136c2f548fd8e7e23ee3be876c91f3035c06a88f091ef098c28788f58dc623ce3b0874c91e306bc0d888cb91960022477c5f5056a12b432648ed850605ac23247438cde1d0a475c0d304c923a60d6826291cf11f403348e58c8217aa471c5f311c313742f5447988f2019a33ec6890cbf015432f867c8cb3196400448df89c60ddc2b148dd8012015432c87790cf5236e13188d98ed6235e3c086dc8af7189c2bcc57b0af2019a46ac37511a7129c23148d1855618c2467c31d082523361b882ea919701c432e877b0d1123263448070918f0b8c170855c918b02fc12d48c381860fe243dc421085221ea460c02b015604dc08f807300cd) (ReplayFast.packedGroup 6 0x207c516840f102a0ebc40888190982170c506858d0e7e20341ef848508420d5c37288088e8f23cc3914357812e02443e6807706ae0d6417a832a8e7f28b42e18a0d0b1a27c440f8819081e205426083af0c36025c04a8091146a194451285df0606159c28687490e8e1df43c0873f0ed613b430182ed085227aa51ac9f1103e28d440845c393e2207c40c840f102a13041d7881108d628dc2e18a39101a17d451a4a39812602441ef84850842180c3b6876b14321df43c087fd0eca1c742f384070472032440280c301e928de4f8881f145a20443288a359462209a2e1c9f1103e20642078815098228b41d788110c3628d42e18826946b1224519862f0f0a1dc43a5876f0a1a17f4181842108262032519c097012a16342c785db0ae2206a518c48912c127c651683af0c3628c44f888270bda185c2e1c6450b86188a4f8ca2d10221224518840f102a0ebc519896f103213044f8496f8bde25ba519c097012a16342ed8a0b0ae220642c7881a946319545164a2f93f618ba516c05700b61202470c5f711c1103e02b805b081e12024f7c42f0c09103e40889ef1442207c2078a0d0a7219444048827085228ae24489e294530f7c4da4a1f943e1012207c9ef012e025420749f18c5e1e143b8874b13e2143a513c5f30bd528962fa8412944717d42f549ef8b1a20442be89ef0b4a135c4138a21103e287421489e9101128862be8097012a195429b85de943b1224501c99f0c5d27be2be858d1022025c04a89ef09aa14ac2d584ff0bbe209c32a881f09120bf43178809133b1e14214899c93df01d403b85c113a315f44ea49cd8bea19124e3c77d038a1ba413b480781a6279415289f504c91a2e34580708e9b135c282465b8a5613fa1d7c41d1022186c02b805b09020fb41d784370882110c4068809103e0f7c242865b104e18143b587810e3a101418686510e9a2064399c5f30c89196e221881f086e203420e848513c50ebe1d7846b0cb6207c21a880d07be121421a880d083a1cca3a6c58d0b56271c40c86e5861a101439187610e9a143232dc6e5104e1ff420e861b0ca2201c3b987610e9a273440685f508361914181858d0b56271c32d49cd8ed61e0438e899587be12144f24807883a1812372c46b0dc91e46235873514051b963fe841d0f221dc439a86e48f231dbc30046e58912280a1d7c0c9075e209c3728489083a10dc221880d103e0f7c50f84068dcb0ebc413848900e61f3437280e08e4b16342ed46e5886a207c3fe846b1431103e2be85da875f032420e861b08d6287440386e5086610dc21a840f1012207c3928487091619443248645052e17ac25f8791103214542da84d5102a0ebc4e884ef0482265413247918c92191414b858d01921f2404380730f9a1e4406f82410132099437187610e9a143c286830711e11c964f787fc8dcb203424283df0192107412084070e4a1ce437289cc943b186c03987cd143a284432485f501c602b41414a1d8192107403987cd143a203407083df090a110c203881f143f1c743c0876b0c01287614b80c9083a10d440f825b100a08e413288d90c01286e39c8736942f006408e89d894231944411473388861ff40bb89e50e6612da4f4c2fd0a09186e30d88228e67264439949c78b56169440c84c91035186e30d807700e6271a4f0c48312c327844b0461b8c36208c03b807308ea12c24b8c9710bf91b7627285ea8ceb08e4126466d81622842335c27104b1186e02b805b094612044ea805700b6128c240865113b6159c2be88150c36207c4f4848308d6025c0498091142e28643fe80fb01fa032420880b107e2030c1a88805101208e421486010ed61db43b786750cd619b436e86d50e6a099412782c5096d286621689ee93d310741b189e8942f015c02d84a3090215f440a861b0ca2276c40d84c3103e159c2ff876d0cd61cfc27682ed07f2285613780c304e1186e02b805b0946120432889db0bea10d430b85c30c35284617683f88c3717d430b8531103214dc40a88010a7a025c04a80730f9a176c3238567052e06b45088419019209a436e86750e7a284c402861b01be27ce4f985ea942706744884a1180ee1f3419382e70bd526564ca86dc941f10f430d4a0d812e02542ee861f0bb1282e04b80950caa14c42ee4a098506201a503c56709d9281618e853508720d5a501c177096d28060d6850e93ff0a944c9826313fb1e14370c7710dc127ee3c289f98ee21d2a4fbc4dd0ab927d639287390dc927ce00b801909cd1c7e38f877d0ec927c60d6880093df05dc30084b712e325c43b749ed833a094a4f5c3591011277e4c8876a93b7025c04a85a50ae2176a49cc93904c9268e23a86248d3f0d8c20e89db13be27a440f881b09860d8c02d805909d2162c04b809509de1cf433a87470efe10fc21a8809101a268c30785d90ca6163434f49a380b60164274858b1036130c04b80951346176c298858d130e20624f4c81b098624ae49584ee93cf23f427749e581a6101a4efc9df07da18924a6c4ef129a18c24f1c6010ed6278633a877f1325277e4ef8655103d277e20e892b13b60d8c40d89dd898613ba4edc56710460fb431349d986f611a24ebc29f126d27563288622925317d449446f58ca21882339c6730de9273e2c7850c8d3f209c275c48f0c5d0d8e27589d1103e0d8c33589d5100a)) (q (ReplayFast.packedGroup 6 0x1a5433f4a6d927e22fa535c96b0ef129a629a861694cf023c04584ba929f204400a801100261c5a1d6c94f021100261d6800906ca0bc41c084f494cb1a6c34546ff8dd21e0a004c037075a0c4c00486fe8e0b19843824a6390ba121442d493f853e1de449f8632929f253c464477985161de2530ca610912123c4444a61912a12144504a5f8482098a52ec1d30ac10d1e1a3834b0bb1296e069840a934b0594090482f80ee01cc25847f992be019c17f85048feb088c11381908fe306d429447ed90ea1f4445e47eb83c2294c2af47e794a615723f1c083078615943b381e28fbf00fc01d84188fbb05dc25c432b878e0caa352c4c90d491f6e0b2811e8fb31a7c40a47d5898613b23e8c2ab0c651f3603e807909651f2e2e385cb0ab91f0e27185ea8f771eec214842d105d1eee41d842b11050d4617d83508f2b1e943ca47b582d2038a048c4df0a3d012604880488ef70fe409f83f28c37186c239877a8f4b108421688308f3b108400e47959122108c41d478d90b610844324781807e00f4294477d898206b4374851108031004133477b88b611dc3b380668ef308ec0ce824c8ee30ddc17547698a7618723b3c55d03fe15923b2c19b12211d8e26f89a4803b1eb400e47618f861d8a3aec7bf0ec11d5e3e3875c8e771eec3ab47398f521cea398c7a10e711cb63cc87308e571ee439647298f6a1caa38dc79d0e511c663d2871a8e2f1ec438c470d8f2a1c5a376c7930e1900e60148038805f1e3c0174085803e1bb2024c0290091011e0148046808b02240188044802b0054042401380260212008c011010900763ef801c8ec71fd400e47618fe200723aec7f900391d5e3f6801c8e771f7400e47398fb20072398c7d100391cb63f5801c8e571f9c00e47298faa007238dc7db00391c663f1801c8e2f1f3400e470d8f96007203dc07b003901e603c801c807f00fc00e403d807a007201cc039003900be017801c8ddb1e3400e407d80fa007201dc03b00390156376805480131bb400440718e6201c2332c7310cc9199e3ae86668cc71d7433147078eba1c1a33cc75d0cf11abe3b486ae8cc31da4330470b8ed21ca234dc7690d351a563b4869487d31dec1f446f78ef61d5a349c77b0d251ac63bc86b08d8b1de436245e78ee2179a374c77d0ec91b263be872c8d6f1df437446b38f021aca342c7810d091ad63c0872a82b31bdc0ac46a78dee1a9a346c7390d1904ce39c8132871f1d841c741898ec206222f3c7670bcd1ace3b185e689a71cec26943e98e320fa2358c71707d11abe38d83e8871f1c2c1c7468d8e1a0e3a10bc6c9042d062635b81888d0b1ad40c441598d660562099c6b102651a06357813280e31a3403840558d0a015233fc67f00a9199e34080548013199c00446658cca0022331c6630011198633080089217139448549df884a277a4d2c015134923e601988f891e300d44784a39898228e24a0c5f3128126a627089a893b7108430040d980660362484c4dd121108ce0468232816f008c05b40b9804602e20d0c025034106ce01a81b2862700dc18942f3804e0bca022c02100890f5e04783d68737025c1cd43dd8ca2276a195c03f06550c9601f8324865300fc1944327807e0c9a024c039009108de04b83dc818f00ac063417b812a08da049c09302f5011e01c8046920b00fc48240df8076037a070c03b01c106e601e81b8836f00f40db40e38076038a0bcc09302f10c0601683008f230e4c3c84a5982ee0b2a52bc37508c51d563b08754933717dc4cd49778bee25da36bc7710dad1d4e3be875294ab07441154a538ae615d403346878d0e01c2528c2150426098a158c2b1092a18ca341c0550e621a0a32ec65d00111bee3b486fa949f08241038262949b17944f246f98ef61be2525c18b0501292623584b6899b06bc266850e948f163c3174a4583c20a02521c4a30c9925964b280ec92bf16044af4a4180e21a1c3654a3f84820aac13c42bb88d611d425b848510b90ae615d807f0571277e18685fd13be102a51ec0d3084e10223a5c74b0ee21e143184a3b91f60932473c47f11cd28e62ff892f0a210e6e1cd83dc946f090451ac29904c51d963b285e691ef06b426488f692e700f44b94a03886a280a516c5b3141b0acc3234a03936227c6015802d07f11b660ce86d9142527ae3f88084919f059c20d47c98982130c45646878ef21a1a36cc6d904991e46170837a8e3f179c38f84048eff00ac01683fa8edf08ec1264087810e11d44114741847223aa39fc5ed0ca6185a39bc7810efe265a303c6070bd51cce2da86448e3b1cdc39c878913251b9e3b887408d431dc4350435788660d5a372c4d50bd51b5637b86e68d53006405689d88ab7156c14446898bee17aa207c45f05050ec623a8086875f260c31743578bee233a043c40f102a27c440f8a2d075e204430d879500b60d5c2e18827010e122440685f708260c8418e830110120fe421480b10bfa1db43b7877d0ee21b543c888010ffa030c4028239033a0942043c9f1103e28b430d83570b86209c408840f102a0ebc3e480930122021c23583df090a10844008a030bfa1db43b7876b0efa1dc43c086d50e5a1cd43c287910e3a114422984b70c661ff420383b1014605340938215019201c407a868901861dec40286a9033a26dc08445c38ca216ac399435793e2) (q (ReplayFast.packedGroup 6 0x1c241ab88990b1e1c7e2ff89ad0ed51c263d8881101a2226c43e84290c021dac498862908f62262346c52b0a0118a62c788d0831303c424180cd00121f1c45e87c50fee20944138855117e228443480d1090e122c45c862906ae22cc2ff876d03121dca314c855104a1fdc3e28887085218043b68773031211ec4594577899e134e1f286e8831323cc11d84c90dd20f9c1f281a70a1e164c34586610396064c0c441a78356069c46540f181e2259c45f447b8a5611ea0fac43707e503c6066800901e229b445d40f183ea1e84402886510ba034443180f110c213462c783ae81e313443e8878512b6181420e8429085a216441582fd123a0c741fc80f106a91346269852f0852216210bc46d042d07d60fa87d10f0a1e2c36b89f912b619cc2ff828b053e1efc40f885101a222d4164876f03761a9210bc3d5096907d610b829f0c661e144ad81f508f7135453c429b86ae24744bb83cb02d212c2118c9ab046d085e14f86330f0a256c29581f58bfe22ba0f7c28f0393066412640cd801210d42f886170a5a033444f8853117e22c4244824881a315dc06888e70c41061e0d686a4819b10d44f880cd144225120bfc3e707ca041446540d18b12188a066c4350be2185c1f984fd0c5100260048a6102fe033444f889310a622fc1ef80d1083a107c4428a69049222c2068c5370fa209243c288b10e4217bc4f28617088620f2066ca61030e215444a88a110d2033420e841f03de221a066c23b07be14dc14580cd1166034445c84c90e3e1acc18686d3110e093c21f82fd01620fe2068c4d70aee1402066c3df047614dc14588250fee1f1426a85ef0c2e110c21f883f110e05dc02181f5117208c435086d70e42179c076847b0ede101426784d101a2033405a819906060c2432e86590a06140433d86650a4a2324176856708da0d741ea858d03460a6c11781c90d1a085a118c17705161bcc39a8a590e1212dc25d829b053a08c4237846d09ff0f4c33441f58aee13fc1f58620830f29840c3884110ba216c0fa841d083e21645348861049306b44c9829f13fa297a0fac3df053e25f43c287890f161b843908a1b0ce61014203824903ea17bc43082dd835a297a0fac8030fae1e7c30b8443087e20ac42c817701a20c2425b82cf059611bc23681f5045e19a2124c52d0a7621841868858848f14dc28041878476298416e81870491081615588e8830f107420f8423030e21f40f7c2fd0a76185c2f48502830f08ec1ef829f051625f43c287830f161b5c37085e70d6e19cc13b8279030e040c08382470592093c10281ef016e1a5c36384c90399091e145823b0fda185c2f782c90ede091c42647ed8a5a14ec43f42dd8476298416e82498492211a16ec23b05ba0a7c145897d0f0a1e0c3c586d70d6e19cc0a2c24f04f229641658127013a051408580b70d2a1aaa382c2ab04c90b7611d83df0fda1e6c3e9829f051625f43c287830f161b5c39085e70d6e19cc202827704f2296416e81870e091fb61ef823b053e0a2c4be87850f061e2c36b87210bce1adc339876f049e1014203827914b200940c9809b006e0b7408186628ccb135429685ef0a3d05fe0048a6102fe22ec44987ed117d05fe0bf886910ca1e3442d829f13321802269ca1d0b1e14ac430417f89d2298411d817f117a1f143fb8855112a228421083df0c021db43b5896b0dd2264425f8405080e0b7414589b7049e064c04d866514f229dc45c84d30aee0c3428282fd110d29e62be850094ef132429588b282ff29840bf889114db260c3e8417f94c205fc3f68850855b1e144ad89da82ff298453687d10f0a256c0bf89db113905fe3c2895b13b61e2c33982ad0d6e25ac11d87bd0fde0a7c1458a59049e09e413b876f0592040c083817f033208bc05b86910d8a196426781cc94e31ba44e54a6d84760ab437483df113a1fb621082bb8c021dac49887d0855b09cc3b687830bfe1fb2004ca610012212c42f88ab04eb08ec124c7d10f0a1e2c36b86e10ce60a7c14586710edd091e0dd826280132984004824710ce29b4429424794c229c45308a7710d21e7c3eb880310ca21743c683df057617f450e876d0ed61b2437489911262091c1248405080e18cc1da8153055a09d4345845905b6198253bca6114ee22f442a877911f6276a53bc93f10a217fc14f899993321daa004ca61001229c644a8847127e216a004c0091142212449f885c8cc702dc33186968013002420e83df14e2107c42c8a6910c213044348a7594ea1f42538c41d07be08ec20f8a71047624fc44387790da61acc26088b314d317bc534400987be0024434886705760aac4be8a758f0a09042f342bb90061f5c402879f0f420f7c26284c7053e25f43c187890d92286c312846b0576239c22884b508a605d40f6837d14e7041c46e400987be08ec0048a7190aa29c437487830fa129c63e9879b04761314263829f051625f43c287830f161b5c35b867304f22964382c103020e196434886bf816e093a004c23b07be17ec0ce829914e61afc45f897d0f0a00242f346bf84760f7c53a819d0bf6130c538847f010e002431987c7117215e431140098986131c26284c107be1e143c186e70e421b24202840708a6114401b86bf020e1c140044a7384760f7c5398a758d661b4c3bc4a7388d629b4538c4c3127e22e42b8862094df) (ReplayFast.packedGroup 6 0xc1404741f182ea04bc25b41ef88660fca0e6c09b01b1064e21b83f6830711d41fb4107888a1da2066c2fd07f1023e1f084048047023c011885304e603342418489091e21244238475086a254c23283f702c202b405180c1023d0336011829f0fa61e6c31987850f061e2c36b8673101e1fec424823b05160a7c35b8279020e040c13b89ff0ede093c106818303e20732011c23b004607bc3f987c1113e122414f828b0c661e143c1878b0dae1adc339876f049e033413b8279101e0b240c98103020e08bc0e641ef811e195400441cd816e1a4436286590aee07320a2c78b0ce6203a011c08f08920a7c011814510421fcc11d863312fa25542418495112617c421a89530192083c41e8265113624d446b86b70dde07ba107c633092a255431888210fe6112411d828b101e167437986f10dae1adc148824f041e09da011c29f0892008c0a286308047023c22482730b1a1b1c0a284750efe18cc4be84830046118c23283f707e60e4c17080a3018202ec460811f00b2020403c87ed0f211b1e23a8449028a167431980ff09061192124c6c708c5023e047824909120512124c80b10a222ec49f8249115d24fe428893f08f6229a382c46f0e0920a645a84c3114d203e14f828b14b1202e4c1808e8ff711240a247e191b217fa382c10308a51b1e0b28466870b12ec1c284b6811f023c3e840a3826e02ac063408f84e6120c244808f1176227423a846501fe0aac051859d84760a2c52c82790d6e1bc2051c489113a123c4488483107610dc051408f811e214c2448704811f023c21686010eda1adc244848304761674424847508ca03fc15582048b3b023c21686010eda124c24a8489053e16743f0880f0d8d167635b8483047611d423280ff040b0a2c13c408f891e120c0478429040a214c449888506ae22c42bdc2ab0a9306b42ff88d914bd0816214841d0912120c139820501462122102c5ff090608ec139876b11ae028c530887d06ae081444c40a388ea1dfc1f983f708ca118c09b80ab023e0b841c9808100e615ec1bd408f891e124c24a823b011e1fcc41088530c021db43b586b711ae0aac4688a51102e09941318071014e028c0d6875f0dd209f42a4859c811f023c249849509121fec3f0880f147d1fee235848f090608ec139846508c620a430089bf0eda1fec405896b086e0fcc1fb8393016223041288627033a1624409482989061194231877f091e09cc4008847105210dc1f983f705c20e4c06080bb023e189c040857906f5023e24984950912023c4b887e1147f2124363860092e3123c241823b12e2214c41e88930c0210dc3b588d70556297c13281ad019222c42fb841692e3120c23a846501fe28fa047c08f011625c251fc6010eda1adc1458a3e937f08ec300876b11ae26fc019803504cd26fe3008493092a1b1a148c23b052226fa4b8c971097929ae05e81408427082c2cd821310c207041ab804310b129a61c88236900b2014008801500261cc219ec3d306120cf2532c157091a232250ec6bd049d280e009871a93a7004c3ae420f8166083a418ca6f016d19be2c788ae81d70f4c25d4023886a110c41840218046008433780ea935b0dbc11b49ab85fa141a4ccc2fd07e525de0c988dc91f723ec3004695876a1012004c0090d2a268c43346238c4a188c2c4847892a314cc4bb49458876105c06489d29273062c0f149358da625ac498897d112617c421e889b8dbe1e0c1328633019224d244bc43b063a10620e1c089011a070a426c20b042606f2375c95b0dd519c63b5877711ae19cc338481784ca294453280d89023130c44747ed8af21fa6272875983ae157a384c28b02de0b2a34ac0090d2a268c38488be807b0054008803c8e13214c45d84490e091a3626a868c8e0b20843f9829f028a18c431983b7092a17fc363c76d0eee25ac35b867303df08ec14f828b03dd1ac620e83f68d2b002422489a310a622fc34a8483091e224c3d8895301921ac429b88a88d6308ec36346958fa205163c586730f061adc3c286d704760a7c1458144841f083c4a841ef849e09e41648a5905960274093822f016e1a5434540f187861e42066c23b03dd002600480f1019a210442e8489053e18cc3c286e10d6210d452f81ad12de2182358ca6d10c909d61f38660819b03c406680090d6209d40688709112d01562b680550eb109d63828897091209d2382c93f0476120c244889d12a60324363c29f12721de2358c6b1047603c4066884b1092122414f828b0c661e143c1878b0dae1b8435b867304f209dc52c8103020e0a2c11d82c90ede093c0f98a4f032e02dc0e686c70d2d1ac607880cd00121ac4425884909121c2442884350e0a25bc42647058be210d4261823b0b1e18bc3c286e113f21434181841901921c12384c48914d91ac607880cd001208ec35887090906122444b889d0986067421a85f108260c0c0c48749139e25bc44c47b1886a17c430b479f902e1fa433447098d6224fc4538435049225bc45146b184760ff45368489112e1ebc40784c3033a17fc3b6896912d61ba427784f1049a094405085690ad60b6414886b10cf503c606680f1001119b60bb80ec81e321a445f882701e2280c45e418992d225ac278866d04a103c6455885501a317fc535876c819b03c424180cd0012062424487b11022227c44e80d11136)))) (q (q (ReplayFast.packedGroup 6 0x1c9e005895e8e2f002c52946d9801626c22c1c00b0b0511e600584788d7f002c48640678016019a2bcc00b0af11aee1cf83008d23126431740c78882031a33bc39306f1193e11c8a3b0bfd16de26e85f30a51069e062825a833713040cd81950b6e069a0cac9110eca06520d3c1a7119206f40fb865e8b6f06ac426850e8337066c0cac19511b915460cb823d04a1123606980e8867b13742db89fe867716d432343098526067c129430587be121420242c5894a105a0f9c32708350616021818483930a2c11d86d883670bbc26284f0830b0c1c19d415d893218ca0adc3df090a101a02fc46300bb0f2c2ae402b8c9a171c324401f8422007a014c18502fa093200fc2070591003e2b7874c801b19544b7400b80161e84015825a8017002c3e382a5001a003c00f878b0ce6057200fc6bb0f5a002c4cb87c6801f1aec3d6800b0f8e1b843c28996801b1aec3d6805f0f3200344ed84430f7d003600587c70d761eb439b876a8017002c02f8799088627c2005c00b001e003419e87190d761eb402f879900ba00ac014875d084218043b5877711ae19cc00f815d052e06cc0ad80f48367002c007800d0eba1aec3d684210c021dac46b872682bb017c3cc823900ba00ac01482650192057407a416d8526072206ac2b305010116149824d005b07cc164401f8d761eb4007800d00161d7421086010ed6235c403899100be1e6411c87930f1e11043d4816d05420c1400f800307c6035413384070812123418681b30d15007e21086010eee19cc3ba8a1b0ee61c043b6896b0f261e3c00f8677008a232200fc7930f1e1a4c01685511482007a016c175058a1afa00fc6930f26003c006801f00160c2405b824f05261d8432f802d07aa1c5c24284ba8613014414a823305a10c16005800f001a05b415086bb0f5a1d7421086010ed6235c40387751436264402f879904961e4c3c7802b005209bc1828a6511920c242a8895308150c16125826f02da0a5c327800b001e00340b682970d761eb43ae84210c021dac4c888d704721e3c00f8267060a06b40d287b90cba17cc1f18407090616ac326464f8016003c006833d0e32017c3cc805d005600a406480f302b705e40ad828282db1aec3d6800f001a002c3ae84210c021ddc339876b11ae017c3cc823904960174015802904ca032413780f302bb05b40bc815d02b6193a33cc421052a05d43bf433d8d761eb402f879904721e4c3c7800f001a002c14c828b13e2107422184410eba1ea4300877f0eda1dcc3b5877702ea05bc4b5870111ae19cc3b7824f14be0994164809b0376293c05b86910d2e1a1c33c8045808a0cf2327c00f001a002c39a864e937710dc1fc49a58766143235dc05f0f3210dc4f841b38d7606ca4bbc229057d25660ef82b30511201e11c82a301ae09920ccc19912ed1dfe300895905951cd614c89ba8e4f0ff411c800f001a002c06480e302c209940b382990c9f0a0c38c405f801e0034005805f0eba08e421686030ed6235c3b0864f04c61c6c0d687b9005a1dfc38b846b1432120c24485c30f8d193e005800d001e1d8402f875d052e0a943e389e71432120c0168717090a00742fa86510c91154624680ea80bf002c006800f0ec2003c006800b00be007421a89f080bf05dc11c805f00ba003c006800b07fa108c069802d0e2e0f7c2428807080e1f1c39387210bda193c36a873504ca0a5c14c86490c8e1c641e589a5095e0a2403f81e50aa229243104a77836e14a2537c5950d0d29b604e8108805b00b4015847507f5298636a826694b3106c219832694a312a42314709853a1c2251fc19f0526093251ec2af14a218c24ffc1df0abd279e235877e93bb0a9413149bf8b4625424b8c19d13ce17fa4a9c0c902da03ca4a2c51f0e4b14942d781b6867f13040d68a5f0dbe1b8c4b489470e0223cc27681c1067e143c2b3822d079e1c924a1c081064d24fe1e18466926b057c0bc48c1833e27722c5c06300c2162a353c7470a210b1e0d680d3061a010c51e87230e4e251c35386d5038203b4163826886230c3c18888ca90c7045423348618ade14020ffc1ff050d210613287ed05461a1a407c4ef0bc60932405c4c7047a1ba20abc0370cbe055a3fdc16101bd055e1d9815711911fb6132821104cd0c161f0830508111f4e009801500751e6e2d185208ed30f8432e465b85fe196a24dc49b0c5d1d6607686a70e4d1bce1a082df0601161e2c389428de31324374452f85fa14bc4c646ef883e0c34106c50d0bc2101205cc5ef0a621872004c20d0012219c32a80b88d8b11ac313459d82ee0b3a05cc20d10ce083443288410b3a1b1421485fd0eee19cc3ba89630ed624c43b98947065a21a414f8a6d12aa18c44be84830912125442d885d08ea118c05c882b086e1b1e1f9829185c2084e1c98300817310a440187d7008605dc148821301de03b414688c901361a4c05c46c5841a219442c820d10d209cc14f8a6d0bfe120c244848f0ed6217442d88d7126211d4232846306ae10cc31881ef05c20e4c43081830b1a23042c780a30176161443189450e6217a43ac459d841a21942ce88688ce3028c1fd459d94da122442e827788ea09da148c29f14b109de2be8626845f11ac1fb420d8046002445f86550419083e0bb80b6841b008c42a88bd04760a2c2ff876d12d626dc14c8670811f) (ReplayFast.packedGroup 6 0x29ce0818a7292f710cc4bd4a8186ee157253fc1890ed929f610e85da94f7004400a875694f316b42d7800a94df005400880130039145e01e88190a2e106a4abc04312ae18124bac975097129b62cb8a6e94cb17442e5820094c31194231811506de019a52fc1770efd28be21f853d0e7d1a962c78a2f0d4907760ee801294b3194436c49b38ca21892164c255142a096a0fdc63112aa26ca0fcc1fb059100b60fc802c82430484033816314a707541404a498b4e16a40084a419482138c272871a948315742b182230b4e1cf22c3c0bb0e19015e02b85868c47015c31147a180ae1e823ccc0570f311e3e02b878e8027015c009401180ae004200ac05700291cd602b87348e4f015c393471780ae1c5a36cc0570db1160e02b858288f3015c23c46bf80ae1afa482c0571209019e02b80668af3015c2bc48db835a236c2ff4a3b833e24440fd824c807b015c01e8011002a004c01f8522946b15c42b04a3380ae11dc239806694070f7c24289b493a7015c00a89d293d7015c25384a913d505b632e865f047a05b2489c91311ae1a742f18266926717a44ae474580ae15e42af473d80ae005450146c388d224a423182c38272243206fc0a901bd06f60d684c1033a13c439e874511ae1b0c4998263037a0b0c1264a2188e6119a508c0570026004400a871893e315744f88560941717a431f855c94131a4c34c49ff80ae16943c785610c8e27c627287478442078a205c74708150dce1e082e506f1079600d837303c9279e2df864c921b058448649b182d626c24e7c52b0a4126c60b18464932b0454143497b8632104a4b9c08101060afa0a8c45708a20544536495f8b621912023c057008d254e1dc8a68929f07f40bd494d8482215a49fc39506f524e60b382b6923311a42318139023d2436056811e8017015c008800a91cf1304276442783be0a02163c057002600540088760844f089c01ec0570079092e21382c68047092c01148c18ad62302293c057026e019a291c5270a451ede3158008862300dc18840238c56008a3cfc7b70f3d196e2bf865a8fc70f2c3f148978992273a3b1c5f70ec520be2fa897a904f163c31848238bee225a3f8c4e10fe116de2da85b6903f087c49c47cd878220ba27dc4fb0f991fee05687fa9037015c0098011002a1caa40cc057002200540098736902b02ec057476f80ae25ca01ec01300790ec64b5876e80af208c02b83b0901f0a940d687a887630ec4313467d82de19f202bc057102a15f4411480d88521812400c49313111ff615287a88e9729843a845538842056a02bc057104e28442a9470d88820fda36dc1e10abd154e2a988228bbf25a44b5880e8aa70ec4312420985960b44104823286c717b42f542118472099a0bec4c702fa13ba0fbc5f30b561b6a075c59b0c62084402d409783ee07ec1684095871a0e1c25e4077892603aa02dc4c10a1d015e400805700ea206402d881f0ffa17fa03ac2a5098206b43a5850e80b7015c41182a5012e025450585310caa00342d185df06c6206c2b384c31299015e41180570f0a256c2ff881f00ea016c40c40758caa28ca02dc82300ae1e144ad85ff103e1634505405780ae016c40c40738ae2189a02dc997101a17dc2a9405780e601d403b88dd129e208c2c68801054a18ac15f805b0b1e06b440d8a330ae219542ae855f103e0ddc2ff80570ed6235c52f8a0880b317c42f5405780e6015c02c801703c2047a02cc07500b21c3408e81e291bb12244c9482f85ca0c9a404c239049d1ff63b58931123d1efe3198153080d1a7e15786308d2b0edc34a45c1823a11922a9c05b0bd513de15288ea87bb0ddc23142e785ce0c9a164c1f70591016e02d881f0fb20f7417684f7102a208c1d884bf0f7d0f76039807500ee154c4a7882309ee0ec41fd881507e61a7c27284e30e1a02ec3fe805b103e10742fe876b132202a41ee8809132a20321eec55309ee205441183b107f60fcc34f83dd105d154e41184f707620fec40a83f30d3e1394271870d0156119c2a9894889ef208c26a84d709ee025c04a807500ee15f42ec85df0ca2170227bc8230762208c27b8626909b0474143480989c613742f48a588ff308e437447eb87f602ec22347df8e220f5a3ecc74309d31dcc2ff405b80b620545108822810f02fc1fd405b8fbe021c25f807500e601dc02d84e90ff2206421a843f0fd6203440480b10fb20c3427284e30e1a02fc4028801033a24523fcc4e90fbe021c02d84dd0fb21fae21f87d307f51f7e3ef865510451f9e08e84668fbf17a430b808700b614dc29e83f30fa70b8c18047cd85c61aea0aec3df0dfe05723e3c243034a27723dfc91909d9149e2f485268f73030c1fb470789e2178c128440181fa03ec05d80e2876b120c4c9433b8be60cea1d6c5e50801084e4638212862721e40c3887284eb123c3178405076a0c4a106c913132208320a7c3e504e904ae22c8451029e04ac1d644f5946a21da013c027004a13d2356c93f08c90d961b287070d591eb63fe8013002a004439647a98472098a16ec88d05ba21b2005c00b0fa5161e00585868c47002c311403d801600f23d0c00b0ff11e6600587ea80f7002c03d479380161f323c7c00b0fcd186e005861a80f3002c03c403b801600ea03ec00b00f91e0600587de807f002c01f473780161e0239ac00b11cd)) (q (ReplayFast.packedGroup 6 0x222a1a4c86904722aa207ec21308ea0d2429582fd09f203f41f5865704520af431f8943057d08a60418abf04510d26109839d060214cc1a486f301fa11d41f883eb045a195c114863f0bf20afc0b3811b02d6155c2f584e5127918fe15f816702d6105215cc4a306c624144e640fd845a084c1f582b511ca0bf4024847702f20fc412d826f01fa11d451982b91175174e44988670e8220f215cc22d0bfe1dac46b82b30a5606e427c85eb0c7e190455f85d307720ae4100463f856a0acc14b85eb0c7218fc10c8191050e047403e871b0e6208e4547872c91cb084c23a83f1073a0bb4180825b0a662a822dbc011100a206c39e8a930eb916762d2855e86c7128c51242b984fe11a2116c22d05710d2e275886c857b17e42f5422d845a13e41b18213069608b417e83f107d611d42db82bd045a13e4555829700921674137893901f116de3d38212869708b427c8a22858300641bb834a857b16dc0b5822d09f2239415e805905810af647285b702d60b04472821308ea16dc2508abf02d60af2472c22d0b6e13e447245b7842628cc2ab85b7056d0d361e58014845b0d34109822d08b62b0c0b582b6845b08b415c459d8f2a21dc45d8867107a0a2c52f422d84260d3411683490b4a231c1f88a330fd2167415b893902c624f605780788b3b1694110821d156a176a2a4c877116222ec2a48852845b0e74148830108ee11a400c822c85830b0425942bd857a195c114c22914f90d3615c821308ea0d342538abf0b391d1e29e83008b6f088410e82008b3b129c321863b02d629f4163434d84260d3400c82e106950d362ab8213073a0c041a682b686970d2c23445578102058c3c88468869b084c1a48477010601fc114821d0f2211a408f834d0a6627ca1a6c6390bb50d2e09c822d82c6047a109c297069a24f4109822d09f22aac17c89b105fa0d2c2ab8ad700fa1ce429b87468aaf29840ec855f0b9208021a5c8e514c207642af863f12d908b611689b10b3a0afa116c9b10426155c2ce8ad7127a0d34176863b0c86128c25388c7133a2b243b78abf052216dc1a5881b0e521304116853d0eb908b6394829704591676109893d069a0884426859c8aaf26c4109893d069a0a5c17683dd0b822984231807b0e5201f401d803f03b20a441a58349082a155c52b855f097e14f44e98a650459295e01f803b082a1d5c03d807d052e163429e89d30c621e144ad8ad08aaf24f41098a6103b2118c52b85e90aae29943224a5794ae157a4cec56104fe119a2cec229118e01ea109c213136224f427c8aab0b3a0af23a3c011133916764d8893d042613e41a688e5155611942ce811f00c21d1c2af82bd14af18fc2f5459d94ae0042109c9b104260ada116c01500221e7449685fd0eee19cc2ed822d0e36067440287b90b3a1cb255dc46308ca0a445598ac084270d3449e82291586231c109836f00f60d2c1fb821d04422aea561c22914ba27c249ec34d158624f427c829705f20bf44a78ad9023a1ce42f586410a6e26763ab84830eba2674319482793f6209a56cc5c1159e118a56bc01107861f9a56ac8b71162061c429431390e20c4c42147b790ee1edc45f42dd85ba211a49ec93d05712b4e43a8865047609e255dc0bd15711e5e45e88b5110622444578827061a27ec44b402180421e5a49ecac309f2239455d4205847608123d1c93d0f452b362418acc95872b0c1a6894f023a2b3c313811504fe26c456982bf043a01ec17b8ab895a70acc46982c695a31e742fe4acd959a1e4c17a8972959f1e44170807c959b22fc319878512b62b2e2fe88ba95872b0c15c4ac986822b1e16f8324958b22dc2c788b09587253c0b18ab31576129c321863b157e29f400a8011023e018c1808ac186960fda55fc349073208da55dc94f02c6118c3c88083056d2ad62e88200956702ac5534ab190ee1de6433877910a518461cc85da869b0d344d88013156a2ac455986109563136c5584611869a26c40098627043a08a41768abb15322a8400d8611157b14f42ed839906011846308825495772ad4313834d0f22118c24189b100260acc14b8985930a22ea55cc20100cd26164c288be956b0d344d8801304421dbc55a84db03212ade2068324956b2acc03f8ab50696005c4a78aa707ed2ad603f801b002e0c04031811f129d2ace2728aaa95630894557c1db03212ab615982b500252aae11482210abd2aa642a88b311b622f2160c08305812a9e09b811e92e721ec441841f11210d361a686ad8106020415b466f8992143a1a6c0830d5a09fc1a684db0a5622921a6c01b069a14f4180839311a625ca1a6c34d12e5100633788b4869b1ab408a80810036129c469836707820c041a5834d144a05e41fb8a15080209540514aa582f6195c2ed4aa3835a1a92550c8a91162214c43381bd847206f254fc8bf091e224a54ec48f11152a6e247888c9533138448348a5837206423e4c7c9114a13244514a97891e224254ac4c312592a4e11c88da92f317cc4bc4a918bee1062547c011002a236c475872b0bee29ba3c7c06706de1e3a0b0c161015a038a0dfc19d037d2a3602d892f0bfd2a2e0d58a898b26143a53dc01314f5253e356879108cd23ee1fd83f30162107447d824e8433176c10c894e880b0f7c242842108092a1e2da864c950b10dc3dc46b58d6a1daa541c0c31375) (q (ReplayFast.packedGroup 6 0xebe27c85490726078c05580fd0a720ebc0f08a4b03210ebe02f83af0906169425484a30e46285400e89730eba1cac38d8739061a17f43b9876b11e6264434e85e113691c8e254811d12b22b5a2abc75d0e621ca4395871b0bfe067453e454981560e4c53081d901fa0a021c9c72301560e4c0788467022a078c2ab80fd0a9214fa3d0c2fb00cd0e4e055855701fa0e4a391c4f90aae02ac07e839301e2119c52981150f410e4e52983928c532afc314439388c611941c9811500cd155e0f180ab15b2120c07887e70eba1cac39d855709a21d5a2abc9b30ec1146e08d828889d714cc4fb41e383c602ac07e8a4503c602ac26e88e301fa13ac1d7c483075e118414143af8fce15743ae87570b1a0eba275c1e30156137447185c114c200fc3ae803b0eae07642ff855f0ed6163428d8931083613ac00e41e38c4e14ac05585330dea0a44124818f0fce03f42ab8723060201940f185ad01060e64552476991920f8c3b44793879a2a52391c2ed0eba1cc4394873b0e36130c0ce87d909e1155e29982910fce17cc4a088d30b56128c3288ac9077e1fc403d454985f61fd2273c8ab10aa06f443443cd879a214a1f7c177106d09660f08288831f1e9c2a482590a9214c41fb80bf0f7202ac2a483ef01fa14f414883010dea28842738557031e1e4a2abc5f109420c9c3fd8418831f152405583ef01fa14f437a829109ce0c0403282490966020c1e5818f0c0e05ec55e44e7890609241fb80bf0f7217b415e85eb097e063c39c872b0e5a0074273842b061a296c39188f30d3a29020c7c18f050115262ab85488feb294c03347db917622fc4588893116e22142fe84c9125d078e2708013036a078a314c01303c61fd410d85da83c72abc00941198b4a1e3a055c0ab0a6202ac31481190a7a1904148806300ca0e743cb84350c12118c23382490fb612cc00b89f30106169c0f1479794be0fda0f1c1e30ac118a629b80aa8c2b297c4a787910c17020455943ef89f2182a12cc3ef0c2a0962305c5eb0c16095208cc0ab01fa04642f6853d0c82194c015829100c6288432384a9094e16cc1a64119815617b456e40ab823211d4055852b045915ee0d68a36857b17d41b18a4307920c9a08cc62702310aae00488788233046405582bd0a7214ac45f82ab109d0c4e56a89fb12850aae18982ab11610c4e004879685570aac45f857b0b1e2a143dd85fd0ee61dac479893111a20c4a155c87312e60aac2fe87730ed623cc4988313149218a42bd4873917a22e44598855110e22542648425061a2942427c875116a2144457858f030e27ec468457b90e615ec4274a5195c6180a497c58f125e261a524ca9b15a11e5e2ff892f06251c7e14c88788b932a5c45e42ab90ea0aac3cb42ff8d5e1a2a15ec2bd015613e402f8119157e1c7a15ec0ab09f2017c17f8119157e14ac124865714ae172452882bd08c91c7e38f865714ad1c7e2c685a91492284453d871f13a5295e10c855e869723441a54a518e8e043c2ac8ab880bf0dd402f405d86ea01720f3c48f10d9046607e81e7095202ac52b8a8700fe13e45288465072604643a380790ab2229252bc4a901021e4423141e783ce235455f80ab09f216942af8ae1159e295c2324acf8b4a157c50a8acf15be1e82570c0ab15bb13e42f541e781560bf4024894f15660fdc27c80fd03ce128c2538447157e17ac31b863d02c2176c56e8ae095cb0c34571c77311e61a72570c7a1046a0d3256ec13504b607ae13780f283cf14ac4a784f908c61e4456e80830372079c0f587a085bb21b414c82dc95bf2aec1a64acf80c2044c03d81e283cf1e4404180610226079c0c88ace95bb1e4455a84a70c952b6e40c87f10e6d02a6054803a8ac71574111856295a31f444384abb8b76074c2af4a878be62a1a114c229129e05941fb4ab5878a1e42554c4bf0bd52a3e114894f07ee12a455940ab929202aa50ac4e503ba157a0ebc4e503ae158a3a3c10f0232285403342bd894a0af2055c0ab0e8e27da53ec8fd1249297e231816508cd27de148853f0b4627da52bc637043128563f4807893632acc12d49858532236a4a6c893116226d44424939847225320b2c165156502ae4a480aa842714644c240ab9272084c0558533136102ae148830100c628843ed80ab04b61eda4d8c8bf117617fc3b5893112852676214886a87ff0ffc374494390ee22c431488b683d7047c00b81eb14c924f614f886e92731bd43a3c53304591bd61488301073a118a2abc3ef04b515261fb8a1504a9146614f8876879b06744334213842611d437a421381fa084a1dfc4a709520b1a1a6c011023d084e109822d90ee0a642a4422988c62aec0408790831b139c0c78013031a16cc32385d10455084e29985f30b560a4418086470c9a018c0328a210ba212a4253811f002e00440f4822b0a3217aa07ec22d01fa084c171834d0aae0b7c17083bf057e181c11443bf85660f344088903077e0052109c0fd04260e74320445f88be0a1a320c5370e8d03f607e82f90c810d3617182e10ac62aac463827f08d205ac1a648e58bee104a408c2b3094e0052320c0fd05c60b841168213146618fc1098475045a03f417082df05ea155c320865704520afa320c2b3079a00542e783bd12f214fa31fc1d90ac50f3615982b5002a129c2d883cc8aaf05ac2ab45f99022) (ReplayFast.packedGroup 6 0x7415287770ce618c4314858d01161edc2418541065a163c04a846b006d022e045808d059d025623283dd010e0fec3a38aa6806f20f402d8036803b183c00e82970129007602c80fd0a7e183c318858d0906117c2e08a6103de123c00e445f9466076422f85608927004439e41bb8e1e0f5a04ac28305020454320405b8eea286c3b6896902ee10b404a84bd0706239a01bc4950ee623cc02d84c1006e124c46486f70df21db44b489810eee19cc2b6865f11ce24440ba82f305aa1434288862d03760b3a0d5c4e30ee1016e0d5859b00b518a63bb86730eda25a431446af871a13b2320c1d900cd00760ec87e911be007201bc037006a1442307c60f0c4222da055c2ed140e02aa314c1f90ec9188623a86d90b96189a307c0fd0a7e183c4b088b108ea1b642e5805903de2a6a307c5ff0ed624c44e140ed819203b213bc7550f0d03f613b80fc8b1f1104461455b883a230c3ca43638a1e06b4429434588360d1420b4313818a0d8a07ec0fd0ade13f43a6414b82aa052c07640fd81fa0c4c43c88b310aa22f41208984862703f418944fd89fa02aa07ec0fd0b021c9c29a81a70906063c2ab8961117d155e15288bc8a6b045428aca3308c913e626884eb852e063a205c2b50566004420544d18bd214e401584a709520d2c26d84d900f6103e00a881b13a61cf4005873b0e7200fc26489290bfe2b9400e440b852e0acc15a840a857b0af4469440b9036274c39e8a9310090fbe253895e87d72214186889281fb252407e4187835a061c11c88f513b90dae462876086c728cc1fd434988ca118c08a836b00cd0bfe08d8282818f0fec06383f285b3016428241f38022274a07ec0fd00b21d320f1c7cd083506e600a800b03e506161ba85a70ab903f645f80fd090614e40c288af10a22a8c45a41859162061426881b8830b17f43b589310c5e163c45b40fd8a72016407e88bd110e10a443988b310aa22e426488bd0bfa1dcc4798a8b0ed6235c3b6888708920ff434e830306160c1c0c288c503c506164598855035a1fdc4128869069208e410886f102a6029c17f40fd8a7203f40c242af87e60fec0618446830b25cc3ed40fd8a7201640c288c501fa118c3e681e281fb096c28283ed0bd203f20c2c53907fa11241b187ef103a22bc4288883116a21942648239035a061c35287490e9e1d4424984950dd21c0c36a821104c6029c157868b0d361abc06c82d90856061207ec0fd082d0d8e2ff877311e62b521a5c11d0505078e0f18504857b0dc403e41eb86e200520f1c5e901fa106a0c7c8b110a622ec549886681fb136426d803a80b3078c1ce80ab00b214b429a87d3120d016607e80ab00b2063c2f9864d0a2a17aa0c8c015023611a20c7c1e308ea016405581e3073a063c37983eb11ca0fc412d82ed09d614cc45f8973117617f43b5893103221e4c45b4191953a264a0c7c52b0155057e02481ea815702ac0f1853708ea0fc4176825b154102ae055855b01fa078c055818f146502ae0f182f905fa03f40af83eb057a25cc0558a3307e211dc141804902c2047408d817901ea294c0c8433f899214420c8c71b003a1ce43ae872b0e5a06b4300830d01a6244c3b5415f8322156c0af41b9885222020afc15f00b2078c1f58a3301fa02ac141811d14a6084a0c8c15f03c611d451983eb00b203f427c82f90156103c234811d0236084c0ea81910372195c0418628842700fc01d841482bf057c2ad81e302be28cc07e818f85da02ac0c78283023a294c2ab415f83c603f417c80ab05020be451981d503b20a0c08e875d0e56007439d8757091e134202ec98b061a102a02cc21303c60e7407e85370a7a19043e9815f00b201720afc6530c1d01760f1821308ea14c422e80fd00ba0a0c310405d83c6084c29b839d0a7a28cc1f883eb00921f4c320853108b6120c23582ed118e237c02e87cb0b1a0764259816902be03d41a588951156221c459885510f21c7c41f841f00860cfa1a5c34b0f0a1e24370872113f2286c16e8363077b21ac422857b10fd0d8e20f86ef07de12da109c7d903c611d41f583bd05be120c3d08363042622fa3d0c1e308ea1f641de8a3305c61e8425383bf157e16cc11a85db0c6e17aa3ecc1e308ba03f414143bd83c603f405582f788ba0a0a111c1d50511078e0f187d904460ef417b460f8bda250a17bc0fd03c60b8411182e300be0bdc298892f0c1e18243108943894e12a432385b3002924be11181e305c20b8c02f82f70a6214dc5478621862622fa17bc22305ee0ef632a862085ef078c1708467022a0bdc03382e30446092449780fd00b20ef445f492f894e0ebc00a43bd8c5612cc30383bc909f08d410042238446078c3ecc2e108c5088e31382228f4322fc00d80190a322b32111c22303c60b8c17c82f5144e14fa2b1c29910dd088e11188bf0906084a111c62703c60b8417182230492129c00a82df01fa16cc2b185f30a52087c4a082e108ce045417b861194ca019a111c65703c60b842338249022a03f411182f700cd088e308823504460802308c015077b0ef40fe8280877b0ef41e585da8ac70be42adc2f50a7d088e0e882230c22019a02fc24900be158c00a45498bda19221d7c5ed0ca628b20f1c1e3031e189c17685370a622a821c9c4610ab5078e0f183af0a7e0e4c05580fd05020a0c0ec81150f41))))) (q (q (q (ReplayFast.packedGroup 6 0x106a412c827112d2046209841705ca1fde3fd84688fb7104c3e684628fb317b41d7865307de1d345374037917e2b1445888a9006e22fa12cc5bb00262ab412c47cb80c21afa3d5c50500b214023d2c5ed075e194c1f787ad0e9b12a415a86488bcf08e42f3417382e612da309c2b504b116ee2dd811d12b1096608d825900fe12a42db8377032116ee2dd81df0e9a138c1bb8564891b05dc20786130919177626484bf0f96177444787a514dd177632985ed0a6e1cfc3d5841d0bc212fc3ec87a50bba20e23ecc5dd0f591f2e26088a88bbb27944fa840e85b30b64449439b8bba0e6c2eb47a58bda1e943db47b993ca20fa3dbc6530b66191a39cc011002a004c39c46638cea093c0cb86628f4b15bc555429d88420a72090c0170241145e2fb8516832b16d43a184dd067620bc2fa8645095a2064110856515560e5c3b783730a5100a601a8028804f009c0ca4275884209d2114c22907e5048e20f892082430484091442f885e255a28bc00b0a2d18561f886148d87128c361470d88ee1c32320c0610c810b0616083dc8f4305ac4084799883e280a3c9c5f313cd1dfe27287988b13136c2c44677878e2ada0f2c08303c9196e26a865a85c30b8433b429d853a05bc3bf4491892205bc25b466f8b2606c4337477d891e291a166c233059906162b781848ef717c421e861c8ee323d4289410784d6041a391c6ad0c9913e632985490bda240c2d8894b02c61194234839509f20dea207c241081d13f600c84fd08d11abe03c807d00f60ae2354c41708261f3416146239162224c3e482d990ee221416c88528587118c16184688b13162428244fd878a0dea27cc4d90bd51346436875710590dc6040801906e2047c234440f853223aa1a6c3890d5d02b605686a908d20e54232405f8bea25ea007c05f069a003c02f84f906990b66186801d8af623d434e400f803a128c25484a70a7213f400784d1081e0b642c0872714661dec1fd80c1088d103e00e85390bd2136c516840e89a300742e5863b09a20b62207c011081d16de15a834b00f113e600e84f90ca2188a27cc01d0a6a16dc29c82d909b613e42688723118a0acc15a840e8a6b160429a87268e4700742db84d909b613e4388c8c500f916de26b85a50ade157c0ec845e830b135c0c2411989ae16942b781190b6e295a325c39508d1184623283fb02c62aca2e3c651134512564f585b30566125417b8722880f0dd438843ad86ce184202fc01d14b2017a138c57113a906362fa8a4280bf017c45d40ab8dbe21d4457857b10a1022e12086e907c20f8c47c88f10922277a02fc01d011606340f1805f0f92171c32584830a7e09c42fe876d0ee61dac3ba88f311ae264450d8a6701561ecc451884b111606b45458511075a1bc42038243048a1dc2325c5c7003a022c0c681e300be1f2429f82710bfa02ac3b687730ed61ecc40988a31096222c47988d7151606b450085110b1a0eb432586f1052e090c12282690ee3035c188427192761e92055c5fd0eda25a405582708b8f022c36c805f116d063600e808b03c61b643b8408b869a017c2e3877d003a18dc31d84a30952129c2e580590b9e17ac0c682e9002a0bdc15783a101160744532477d803a171c25186510ee11da647885108b8f14fc2e385cb00b209c62c782708b8f14fc00e834d0b8e19443b487718bfe1dac46b877311e61db445488b110ce224c42982390ef91da62fa8a4312f6102a12fc51104be1aca3b2c8930eae20f23aec6e907c20f8c478434d8eba1b6411642b9869a00544ec402992d608ec14587090dd200a43b441e3894617d43a183ef005616cc0f182b9086606e20f1c4a302ce058c0f184688ebb0074328822c84e309c412a475782ee12320a5c14b008608ca3aac87710ce1d46145823b11f5078e2fa834503c50e4e55888a880bf017c38b8393022a00742ba857108ee117c46a846709521c8c1bb82c70e9b0acc522807a8727017c2b8822c812b1d34232405f87261b6402f809504591d3e00880150ec11d3655983fa87270074328822d003a194402fc2c9003a0e4c5198a610e46017c25485150ec116de2db84a7046d04660318065023116de2d286450c9617a450581851359017e271837700bd0e4e00e85a50fd2076446f855f0ac20dd41c9829705660ad42db43938bd20e4c015431380c20c4a045c08b00cd1d0e25189cc823304643a180668e93036c01d47438bd20dbc4ff470d81821c3239eca5f07f51cb6216882a8e57047403e471b88820fca388c76708bd1886216883c803b188400e40a1814202da381c5db14d2158200ec01d117d1be622087b88de71c5c28a46ef82360a1a36ac22105051ac611d86b28c831c5c2d48a5c8c5303fc102462590da08ec42d4495948a12543ae85750e2e0ddc51988628c1f1f4442b457380fa0dea28ac4e5030a004c2d48a1488f3138c1bb8766803b14542e5801d0b0a11e431240fd8e2203f228ac94900391256522875d09c62a0200ec01d117503f646483d702de12e200ec60f012a03f400e88a888bf28cc530401d8c1e007404ac47500e5022e5198313018a2b0200ec96101fa14fc3078075003a22c203ac57306de0f6c17d8473074100763078483003a15d451985150a4e01d43a187730d6217f203ac4c101560fea01bc07510a5007642989830bfe016407e853f0c1e) (ReplayFast.packedGroup 6 0x18dc2f484a7046217542bf81b50e4d076e52c81db01e21f9c0c582f911fe1d820edc02b0232003c251818b07f60fcc22380c10e4e141a0dac4a7022a119c36a84f906f5062e2518119005629644b9848311621f044108893110a22dc45485fd061a277c3b5820d147226442c8808f11f1018e00981db155a0a02015c8e30be61b9401584a3031629642f9811903d2288c26f81b500c6105c462841d040907a625185f30b6d062e01585ab031a0a5c08c8a59094617cc3c988ef0a2e0c8c20d8413019210dc06f825b117617fc3b588d7138a219a079c8a910ce25c4429402b91c616ac01580f3031604d42f9864d0b6e07a426f8520840b22ec11489ca83d317cc32682b70b6e08941928522826b17cc04085bc805717cc372802a80b3103c449402b81e6062c2f981190b56296401586450b960164308846b146607b409a82b70be602040b1882d08d2006c26f82e514ed04d62f9897300560a5c13f88bb0bfa1db43b588d7112622dc4548877098609041ff826481e703cc295820481e729642d581190952129c24181e9007a03cc2358a3303da09fa079c4a9094e16ac0f4803d023217cc2df818b01e60c94291821b05860c0435d83990bb103ce024801909be0dc40488a5f08ce0b7c1fa811f02c20abc1378447026a03ca0f4ca590232129c254848303d211ac51981ed058e09fe4b98203159608ae3ba8a1b110a299c3e087f3112612dc25a849102ea0f5427f422992d60e4a0f4ca59094e12a416381e904521aec02c42298be6129c25485bf03d201ec08c818b0fd608a20f4c11914b212a40c58019045607a445d422b80b2253c2c5811e83d304644b985fd0ed6235c26f80190b5617cc25384a90b7e062c15781e90c8e1ed4112852905ca297c23383f5023e111c09a815e83d3137c52c85ab095217cc2e8863b03d214a449c81a309e907a600c82e50a3a119c115811f00c207a2102c5f309aa263417c83ec8353081443b418b8be6062c26e85b50b7606442038a87056a20620c8c5f3094e12a440c418b8be604640c585ab0a5606443c9802b0b86191414b82b50b9601641448a3308e607b417b8a27097e138413f837b0ae60e8c46288bb12e617f43b588d70eda25a43e088210fe6224c44288a910ce214c3d483cd09e219e440381a905e219a213fc46904fe299217bc4df0a360052144c46308ca17040f5811504fe0a24175c4e10ec10a261d688188323129c254819108ea0b1c10fc2b305ed06462f984a9094e16fc4d98191058e01ec08e86d48323062c2d585f309be1e8427c89410ba2172c2e7819108c20b94144821f0a51064602c84df05d6119c1d0851d022a2954033418b8be6062c37282910322129c2548873158e16ac113803d01221f4c03d811d144106463c986f505220c7c0c8418b8be6062c3c985ab0c9a0ad401e831f007a13ec27085ea89f701f408e8469078206dc291431f8be6137c18f42858be6211427082bc831717cc08c84a70952062c2d585dd007a18ec14282c287df08dc2ec42c387f60fcc22380bb09f50a16519845d05090466517811880c70b0c1bd882d00c624321f6c4a709521fc208cc1190bda0fbc32985310b561cfc46186450c8e12a415b822507da14821f7c1190bda194c1f785310b561d342ee461982ea0b2a2eeca0d007916f63268163105a11a417280908b6f16f439144fb80f6137c2f543ed8a46137c33b40e1803204742db80e10b820fb405744f9894e12a400a43af894e16e41ba840708d2138c39542d98022005401c413d82f204ec09e83f68233194c08c422181760fe20f1c1ab010e01ea08cc5ed09f2252c25483ef0db204641d782c6823313e451781190bda169432381e307de1b643a18221043a1c0c2ba8a3309f60fcc1fd841d0162110c463883509820b6227dc29109f6159227cc5ed07de188c2f686d909f21d3416344f983c613e4221873f0a6e1f2451786d905b1078e0f187b089f328bc31185ed09f21d343ec87a51036005400880130e721cec264849304971d2c2f2824a89f3188c3a18a2f0db217b443785370c3209b427c8649090612a440d8a110bba1eda27cc2b70c8613e2437c623145e17b43e487b7095215240b18469105a0ba42f547b790361eb439c8a6f1422124c120874a8e8717b4481864709520ada311c5ed0db228bc51685b30f6e1d0c10e839b0a6e188a41ac83510de123444548c7906e2234246887085b30b6445848c3894e25e23a5c30d035a034c3a5869c8fe30c941134371908a0b94113413988d2118c09c83708b7f006c00983250b7e1fc20c5c4e100262ab42df818a862f16fc03d831701211e4e1598792863f16f418f851e91471b844e248739352004a1e3c3c70796147a435c88b0e8220d2431c1d90aea157a325c11d0c961702425c1d5050d192e3258a168a43089c3b789050a4109de2a582770c61146e18f88cc836b137c2708838831714840da818b0a3600f2113c525044e147a422c3c50782147a1e4c52107921492409c3c1069d1bfe11c86fe8fcb136426d807a869317040ed81d1069201ea3d9c7b30fca204c3344839807e00ec20d482f90ee15ec42946d58daa0a1a407c8b110ce203c42948279162214c56288b714020a9441348118826105c4088319105d1fde20984170f9a1fda3bdc26b0ef520be3fd882d88d224fc23240ed81da)) (q (ReplayFast.packedGroup 6 0xdec23b811f0436024452c80aa80b318043b588d700b220f2048c5f30121031e06a806381c200ae03188c5018e296403184a70952004410f802b00520bf408c831e801f14cc007413790ca21d40e488a6818f129c2548063002200a401582fb129e044c0338235018e046452c82fd01e216cc3cb8241068e159c07988ba815708a417f80aa8057018c015846b0906296401481190442088a015c4a700c612a400880c70232128c014806300561e5452c83fb016204da063c11d1201018e25484a714b20b1c01481a905ea031c25484a700f6018c15e4327894e12a4161ca59058d06a606380290b1e04642418a59035211ac111c8bb143220f20d4c0c707f600a42c784a30232156c52c81a8826f04dc16141a9816222ec09bc6010eea258c3b240c78952129c52c82c70052031c17a82fd02322964251807b035211dc519845d07e2088c49a832b0f2a08a436f876d0c0221d409b889084470acc11141a9818e253c07f802905ea01ec08c8a5909460c9c0d488ba865711043da82c0864f12a42538062818f12a42538a59058e00a406385390fca2572063c11914b2031c18fc2ff1175072645781c910a10bfe2ff82290ed90b0613780f6818f087c0634137881e20ea063c4a3005204641f980c707f6110405881370daa08de1f9841d0581064611b885e827312a425385f309ba16d456d81910e6e0d0409c405980b221da17bc2250c260042110c44104410b0616082c390ea2244246883a858317f43ba896309a21d44415875710b5086e1e082e510590386014871b0435005e01484330882005c07041d1856a0bfa06aca3303a2035209cc5f30272269a15ec61504b50a66172832a851b0e241c184b4851322dc26188a8848312fc51387c8846f158c43541b9808e0d4a09cc4df09c201ea015c0bb08820fd2014c119005600a406bc27111750206431845e8057035c014802b0232169400781b9010209fc09c408181020abc23b8a3308e61c5c3f482370bb207f446f8231918a01e209cc1b9046200a42d280d7051a11dc519871705321fa41ba81390e2106e6118802b0232003c01485a501ae09fc120818d05820a2419381b902ce24a2144c5a511aa0dd423b8a330d861c5c1dd818a837300a406b85a5031a00ac2fa828903710abe1ee846308ca0dbc08787170e8d0a66118802b0232003c01480d704e21694146847714661c5c3f4874f0052169406b82890c9a17a455d428d87ba1bd404a42898582087437a861108ee11cc38b83ee848304644b98119005209c401585fd0eda25ac1188877001e0904454827f89ae2182120c2710ef108c601581190052035c2d2845f044a218c2f4864d0592102a112c5b906ea242c1d7421b8ce21192106c5790c4d08161c48338836b179413c40d78232035c52c88ba81af06d4176802b023229642518973090622c43e08821110a035c44941b58052129c2d2802b0232003c0da8a59094612a4157814b0ea906d623b8a3308e6116c38b8237031715840fe85d8829716ec16340d78bfa1dac4c8877311e61c0418689df011e26d419c820d014e035c2f083ab0ed100a6014808b8232171c45d4029811600ac2fa8029036a1aa421b818b146607b423a846b0bea1aa420e88b10f8220843f98885116e21dc41e84c913de05dc50c87730eea1ddc4798963143619cc25e83a907aa03b4286858d0b26063414b82cb059e0a3432f86cd02962322076c303066603b20dac08b036a288c0c584730bea28cc014802b0232003c10287d3150626e43fb42058a6a23fc115883909b20be428141b5831611d40458885116e10a4301877311e600ac08c84eb005622c4264818d0b1a0d8a045c1190056062c23a81b512e622c444288b70992224c186887710421f042fe876d0ee623cc0458986836b062c10283f104b6062c102811912e611d4014802b001e086c14b81b50c0214d417c876b03d2235c112422b823a192c27e8469077217640fe884c844b224c43387610e82271408e883d0192205210dc02b0232003c014834b036a14d417c81e90ec1081608c818b08ea00a4015800f040625cc30087c90ee623cc4588893110a0c3434e8852840714d428341b58c0206d43e4876b11ae1db445887c11042224c44288b710ce22a42c88807061a08e43ae8a38836b1dcc47988b1112622144c588b6831700a4015846308ca1f340da818b0052119423182030f2202044d8818b0052296423280ff0353219c43b8299112606a437589da8407046452c82af0eaa062e0158119001e00a42328463022a062c1488ad90e4e07a626d85008317046452c82af031600ac2758a590052118c232811b022a170416383670fea0af20dac5f50fb6106c21b87fa8317020c01484630f2201fc04a834901a900a652c8119117604640148a3303da11ac52c84a312e6120c1df8203045617f2014ca59023222ec0158119001e06d452c84a312e6062c0f4861505f212a425384a3090600a440d8a6f00221ce40098a11061a1cec04286ed0bfa13243b687730ed623cc106808b8a22164404540298946120c12d820311621f044108893110a22dc43b8867061a13244ed876d0ee61dac3bb88f3041a19cc014851083d30abc1fd83f3088e02ec28184d909b61c643a8873083b717f447e88e68053164401441b594b2046445d802b0232003c0ed818b0c7a) (q (ReplayFast.packedGroup 6 0x4ec31885110906100c0aa859b14de232420a865d060e10cc39c413b931216641d98512822717942f08a010c5a236a085c5f512d903ee0ce818881f3004400980150ec2011e32a86d88073123c089400d8022004c00a841d008e042c53780fb0f5a00fc01c80f904d62014249841f0e7214f41aa82ed05fa1ca4023841d002a004c0088761037a003440d40f981f603e43d640fb8022004c00a841d008e03ec085c5f10f0103ee2118a6e81f3107400a8013002200e400580fb01f204ec0bc404783e6011c2148738808f07cc20e8013002a004401f800b0f3a084c48d85f5008d018603081d90e8902e61f084cf0dd1011e53d89e103e500de01b85310172011c08583f6806f22c406d84350be220f445f8853035a00dc433826d101e1874371853d0a6e251c44288a9008606fa01bc0db0be200dc4b688b1117e22dc2648826806f17c401b87c30be21b741b5404781b617c421a861d107a11ac45f810b008e09b43b183f901aa0e741808357140a120c1e7871d0fb9042e08580bf04d9042e48384df05d5036e449883d0846042a01dc0dd01b621cc01d41498bee10440b48226828f17c450741418bde135439286648273208c4a880dd14f104de1af85910a9504d60ba812905a1047e32987b0821720f445f8a9f0216264a056c83d10a6227c442889302ee02b402180d30eb1046649888dc82270a94319842302171e143708721021503de26f80f68217293427b40f785be2512071c2870502058c4bb40e1854a1c7a06ac4d50a621f2c32d81a700cd031e4c982a511461e12056c0d30846056a055c3070616232a04ac46f02e5024e260892a812312bc00784b2811714ec499408789aa1a2203ac149028e0992031c5f30e65017e2f487aa80b30b94192403d89aa14ac28f402b835a0702014c6590cc219ec35581c7051e042c13d401989aa273a00bc75f0b3d003e02f8a33002e169423b87170fd211e4007823100b1003e02f8a33002e169423b87170fd200ac00c81190052003c52c803d045a13740db81f680b3005c08c8029001e00ac02f8a590b4a28cc23b871700b21fa43a7405987b20dd40c5403d8b4a046411280810c2600f402c405f802e235401580190b4a0abc16140598bd2102c326402b802e00ac23b8a330e2e074c427402b8032005c2dd807f08ca2acc12d80170b7601fc00c8465156600a4045802b08660fda015c0290056046452c801908ca005c1ee85a5001e01642dd82fd05da01fc559807501220fdc3ca8601010e1db43b5811312d2235c03d81910a2a159c47388b080b301fc04185f3150e1374290402b802e16ec03f8095003312a42538a59058e005c02c801700320464014800f00ea169437c802b00c60314335402b8952006401486f90126046400b800f00ea169431b86dd00be0bd403d80bf07ee00ac043c71700ce08d41a3405f8dba16ec251802907f6021c0f18a5f062e0a6200cc017064e006402cca3308b6190200cc0290232003c00b80750b4a0164031870d002e169401480750232003c02c806314b2017c00c82f505fa12a425384a30f2a024c015813900f6145427281dd0ace15942308141016220d446384c101e604da031c71700ce08d42eb4059895200a400b801905ea02440498a5900be018c08c8059005604e411640598052005c03a80588123161c38686f300f5018e03a85cd046a1454033807b0e1a024c015405f8952129c00b8a590295006625484a7002e296400c8a3308b6190416340598e2e019c0e982008057044c535401980560064251811907f602c411b402b8e3600a200cc4a9094e128c24181190052003c00b84950b76096417b84f905b21e7401f860106a60d543ba83cf0882286c4de87ac802f04641648029002e0bf452c8119063e005c0158a5900322ad42d985b108d2046c16340198052005c17d811914b200ac007805908ee28cc1f881d100be035407087950032046401481d114660bd452c834b0c9a17cc03182c7035201f2031c07b039e047a02fc02900c60acc005805f02c2038c0ff822a80c70d2c0c680e280b300ac014801705fa0bb408c8a59001e118c2e08791050a2a8200cc297117618043b588d70ba5005e00c801714b2046401580588033018c2398477002e00ac08c8029001e006439381e90a06088426c86ae8033005c08c8a59003216ac05540198052018c2398477002e00640158119001e29640488135015502460148441057202441108918802f00ac00b81190052003c1014017823200a4007802b01ee005c056801914b207440dc40178052005c06341b99466003c16383d9008e0d4c18d8315007e06a60ea811f89d60a0207bc0290232003c015801908ca046c23180ad14b20b1c1ec83c1037102b601581190052003c22080c703a202b2063c64b023a024423440ad805600a408c800f00321104056847714b211040bc82c707b20d3c181831b018e017c13780b101c603da063c7c91152219c45883cd122a214a056c46308ca170408d81eb0122004c1bd803f05b20f6c1a8409187b2204a00cc11914b200ac014808300fe018c23b80c701220064056882d1566035402cc0e10f2a016445d40e1805217d4219881081ab05e422082c08123031c031847300fe020c01581190052003c48c837b05d2140c08c8029001e16cc041806308e601fc01580c71232) (ReplayFast.packedGroup 6 0xf341284261953e07fc44988bf055a18ca09cc8bd11562a34459412391221724242800f1139022e22c8455029e11bc02e40318ed626443b988f304be1022008c0470bde22c409c8011113e0f7c2f6825903fe048c44289970f0a0984045803084c3095c2f685f1008e036a12ac1e90dbd092614a86188483038c00d421f811a006a03fcac500fd08461ef81a8806322c4454889f10ce13041ef85e6805700c4015821e838f00c401581c6841700ac018820a81f300ac07c4199805600c40cc40ab806200ac0554029805600c401441fb8062198a02ac02b00a903f6018802b01f907ce015803103f50786018802b14e5075e018802b14d905b6015803102d904ae018802b0255053e018814e833700ac018819a804f00ac0188026836f00ac0188840835700ac18841578056055a0bfc0310056205a0b1c0310cb904ee018802b02fd0436018866081c700c432c40c5806200ac4644091806200ac345408d805600c43434081806200ac3474071806200ac03840798056199a02fc02b0d050176015867e809b00ac32f401b805619ea009c02b11e100462f88011009a17b412b843f0036036c23a86270026060a026c04d1466006c2f68009041a07642f480e310c5013600d85ed0012083404082110371006e00880470be217bc21f808b0bda09644588a9f11522b1431787830036219c0f488528037095c06d4011803600442c0805f0035004600d85e90f560134519804700ba253c00884430bda17c406d405d803628cc2f483f30c12140a026c26d003717c42f785ed0bd2017400d85a7065201342ba808d012218fc0eb820d0012096c1f881ab00f1023602e801b03721564377805d0036156414883770b5217b4106808d07f200242f785e9021902362f6860d04aa0022026c05d003606e42c680470be217b412c8a3304920dbc1488559011a019c18980c1132a013200dc05d0be217a4040813b1466058c04884630aba031400d87e282c717a402e813b0f1e17b4040820d05220c4c004413b8bd215d43b3855f12a607f42ed86070bb102062f4808110c6186c120878e80bb017409cc0470be2224a02ec0470bda09642f885ef091e22c44428ac5116e0fac20f805d0d4a0984412410d914a01e2046c3fb07ee10fc148401b80361aea03fc85311620fac1474035836e22a2019c43b02720c743b18a9109c21d22018c0330fde023401a87d7006201fa046c0330fc21fba019c0470fe500c60188033085a05dc4b28600811301b44ae407f92761f3a036c4db09b209ba035c7350c4d01a60f081d9022e04341b68066809f01fc0b1404d841a23443c286e103e500ae01587fe80970444033402b80d201ac026806d0096013c09d879f011a022401582b9103a251c27441c385ea0fca09dc8210276200c15c881d009a01b4027806b009601a423d87b3033a070a15cc047104104ee410813b008e20720e1c5ff1246070a157c4dd137d090608a82408533135c2ce428f91d206b43b8428584b222f213dc5e508a50246124809108c509b626b826c84df02ec1fc41d38b52157c0e9878e84db15bc3d541e383c60fda12cc047117d05160a289d6848f137c270807881eb110c09e80bb01e9050629681408483084436a846508ce0f0c0054211823623b20e3c2130d0e29b424d401592ce005439a861f038e096c28285890421005600a8626846f121c23683d1096908d62fa89cd0c8e0acc0c64043808619b20a5c14b05b906de4588853098206dc2bd42318b361a7a0c6c4ab031908ae1ef842514e1089e08e80ae844b08cc167422382c21dbc291403b86420c8c2fb803a8443127c3df421f896a12dc1c3867c843726242cc89a48427127415486328423136403c420d808e21da105c3b704161a1a101c80d11fa1f520eec4df09c202a209bc4c103b903de00d80f6817f132409b4079817e01e2088c11100f1045e08b8078817702ec03c411d823a01e204cc09900f1080644f8485112507fe15288be83ef05dc41e41f38a32174a0f5c0c108ee0fda0f4c239098203ea0f1c0c10419050600d83210281037621e80dd058905ae25585b11399018e2448a46805f0cec031816b005e02420eec30d0d4e26d20dfc6e311e6251c36f8969098206b434e819d037e0cbc49240af815e01e20eac5850e69074643c823b10d1073e31f8061078a0b820e4c85b14c6123c007886882f705ec2ec41c78f4e189a020c04101dd070626b856f048d06f61e48525158e140a0dcc5a70b52002a0dbc8f5140106a637f899282c70a1c1408163057d069e24884b502120e941b24191856a0acc005418d895a002a05ec0bd00f1062e26584d282f32a440a488e482e70f1c113416989ba0e5c1b9816880fb1224443407b82d6233a03cc07900fa01ec00541698a9e147a0b0c5af0b5a002a0aac4dd0f35052e438840f106d04ee2fd82c881f3065c0018551049a04b441840c594661cf201ac033006a0842042c62f042a18ca01fc421096d00be35686470796192200ac1a700ad004e062857880230fcc1fb839f0a4d00360bb842b0979002e00582c314f5002e005881b054a00343b58931123e163431984830a2e25f4537400d81f207cc0068604801703e40f98493001a0b0c53d86050ed6235c498877311e6004c00a8011007e1bb4042802f001606b415287c704d227742f182451326)))) (q (q (ReplayFast.packedGroup 6 0x2be3bb86730eea286c3b588d70ee623cc3b6896b12b622fc41f81930e6a07b421b8183000626ec176846b00da21a411c805711560a141fe87c5015e0b4c17182f5039e17ac44388b90bee10a410184c30ad222cc53880fb01f219bc1f3814f02c61b3c02e801904660a540ba813503e21a02057c8bf107e064c08f89bb05da11f403680570e920c0448e84e7116501b654287a71505015e00a843700ae00442be8089086e064c4dd82f9023e1d240578117027a057a02bc0c100ae189c1f8806c82ff0784023408b801e000a023c08b08da1152017c195005d0046023801081b3282406c417d85ae0dfc0d340438856010a088c4e30aaa04441434179841a21d20b5c36106ba09020a3c4c30eea286c3b687530eb6017411b856906ba16842a541138c021dac498819d0559035639a80d4820f0e1425b801b025e0a5412740dd809a1f7a06dc56f09ae157c4f4855d12a6086204fc4e50db5000e0a380dd10ba036c3b588d700061ff202cc1ab047e041a001c14701b61dac49880031325001e1c580548007027c44c8113028e037442e80db0ed624c41588231100203143b6848f00b2000c00383e9101501660a3848f058e227404f88990226130406e885d01b61dac49882b104622004062808d00b21ddc33988d70ee623cc3b6896b12d21ebc0b58179049218c400d850b069a016c11c89c504be029e053817e82f30a940a3416b898228ec016819f047e18b4496816305aa25fa089c14701b61dac498891f028e044c24780dd10ba036c3b589310562027c44c82311002024434d808d0d961ae43bb867311ae1db44b5862d04721ff44e288e9008a06bc11981a1059e09440bb81cc8227036c3b589311326051a04fc147054a051c06e885d01b61dac4988633090625f444489550eee19cc124805905621dd450d88d70ee61c043b6896b0f5e08e403489c5008a0234064801b013e20cc0bb85f706ae106c43e830307aa081425e409f828e037442e80db0ed6235c3b68239138a24c44be88890c62255415880e502fe029c37484bf0d11016606d876b1262051c02c8899076a044a02cc2c7113a10b40a380db0ed624c415880591091007604f801c81db05dc50c84bd090603b2066c4330199051e44f8a591141050614a864e826f189c099c28103b21cd2090c23f0219047e23f812082270b1c44e842905b20d5c43e40d583860352083c3e30dd101a611c8a3c8097077c0ec806900160da40f2804a81ef033c04640f58546031206fc17d0486098a06ec2c70591036e16385ff113903561f983f705f602f403340bb85de13b2056c2950265022622082e880ff06c4150826280b31dac49882a512aa264c3b988f30462016446d81130122178c122869b04be100c06c4059835a17fc46c82688093121401f402d83f200b4049403b8866266201ac84500b1007604d826480331a64243848b018a03643f640118032004421f853d057900664428035003222a400e88b10982004441e88930496214a01bc917011a06ea00ec5310022007415e843501b500d621a8011003a00da008c0350022095c42988b1035a007445f80191152219c3fe853d037e221201ac5310023110c00c88a9003a22fc008898f03fe09ac43383cd047200d4449889b1552062201ac011131e09ac43382390032110c00e81ff10a622a401a88b104aa23a201ac011131e09ac00e88bf0032002443b885303fe219c11c8035113e0ff454f8a9904b2031c07b80c90176089a01ac2c302ba0afc45882890346055200cc019003a036c12b8537003200d400e88bf0022219c11c803b116213540de81a3057e227c22181eb0d7d00ee4338239003a22fc1528019006a14240e0807e8033022405680d510ce00d4008801d117e10f44b7823900760b1c15f81a30572006201dc141087a14dc26a899b0092004406e817910e600ec07a40ad90a6004429b801d117e22c4044843d0ef6219c11c8187058622dc44f84d70ade06140f580dd03a6002a044c537086a0af201ac0350a7610e415e82fd011100d629788b1003a22fc0088035088a041c4298867035a08e415f889f03d61c9c174403581b60076517800f058e221400e820111260f7c20f8853015a14dc2988034815b194c0088617088600744498885083e02b201ac8a9116206b409b401d8ca6088c00e858d0b6216cc005818d0a920ad4106811f0a6e00d200ec2231162194c4428011120605ac3238235095a0634106821d073614dc429882f115206fc2608867003a051c18180de8447194c29885ab12de0bac481816b095a103411142eb8ca625020b9c3570bee0c74252817285b3108416c406d80da1412090c47d0e6a11d4090884a85d30bf403689e885cb0a7c0ae42d98bf61e5443d841d05b224ec3c642d984720b64445884705ca0674058864f1126060c17483f705d61cd423f84bf0bf215e40e7828b10d90bde02f86d085d729fc2ff42e984720b6444583f901620b9642382df833a1af412842d985fa01b429c895c858f011c44f414992a20d5c48e85330b5a0522162c6fd0121037e00884350832037c12d42c3835a0afa160c0830b6205ea056c00f01590afe46e89fd13b90af639f80368573171434642ad90aa275c421428f8a7226aa137c60f10d109b617d81ee84b3096454f886701b607fc454863308861e141fc86d70162) (q (ReplayFast.packedGroup 6 0x182c0be406f82e6189a02fc8090069010e2708688805704f4049818f050a15ac2b480990ace1224021802b00de0a9c31a87850f061e243c586e10d92286c33986c500be0a1424482a70c6a1e2c33987850dae024c261802f127600062448099006a06a40008249029e017202fc1770fba12dc21580dd05960b3c094827b149d00ae021813d0206063c14280930986159c01586c502f2024c1af84890c5e1e0c364875308aa153407f81c5050d00ae021818f050a122409e80930ad615a404c856700be00b452387850f061e243c589f90d92286c362802b018625d404080dd07ae1c3c389808d0e16040422983df08620aa40678158818705d40b7821e81030cc44bf405f827a063c14280930ad615a426185670d8a017c0858175050a122404c86350f0a1e0c3c4878b0dce1b2450d8673005612e420e80c300e20204368871507ae0cb419a80d709e224ec01a8295033a0b32061c2850912050c080815908a603241ef803f0bee105c0c2841880bf159c36284890132017c02686d1018a0aa40b786350f0a1e243c586e7143619cc01580fd097210ac19a802f09e224ec01a819d0449010e09e818f050a122404985670a86010c06186c508a9030e364878311b9010e0498543031e0a142cb80110b2a04f42b5856902160a1424480990ace18cc3c287830f121e2c35086d70d92286c33980430c4e11ac228802b04b60f7c12380c3007e052406b40438912026401a8249020a017c02681770da20314167814d0466189c021846b01f904162448001049201740a786c508a1040e0c782850322063c142829f0912024c26186b70332063c142829f0912026404985690ad6040c3a986c9027a130c2b386c502fd040e36486b7091216542cb85450a86040c237804d018a041422c85e504f906662a38a750bca113c13e417f8a9a11440e583e502fd040e2ca85970a8611540828103043d065636486b70e0a040c0da4185864606120c8c78313ad063e52c813c803f132400f8a88831b13242c88926827329644334089806a04e42148088800308f40004189889212020c2c4490961060e22483788007119c001418188c6000a0bec4650005047608e800282f711dc001410f821e000a08ac1150005046e08d800282e711d40014169894a000a0b3c3750005057e250800282b70ddc00140f986de000a014c23b0051000600080f882ab05cc14d40f381e604f2012c0250331054e310813c829711f413641398e5a00d209ac99d02f102260448858824b020c2ea401180221002091c0110271047e008812282230044414410b8022155a084c01115a5038e008897281af00443dd40d1802226ba054c01110a1026600887bc8127004445a40838022195a03dc0111105012e0088446807f0044448403580222192017c011107500b600888ae804f0044453400f91c600bc0168271006a16942a0803f09c615741ad813d0096003c44982d900061f0401388b080970b640078003112608041ef84510d6a17f201fc011005e238c0168271006a1694458806d1176003c001854105b217f43b6877512d21b241148a1b0d4609cc04f8099009622a44498201079a00fc26083df08a2114c278817502f9012e16c800f0006150444980278bfa1dac4c8849707be1ddc339877311e6251c3b689691152214c237846d060a056c260830f14e202940cd802702a607e402a403187ce08e43278197029e1b3c104817502ee07ea017c02f0062109c47182710095019600888bb10ee22a40688852809700441164031802200bc041802d0b4a238c01a800f05662aac10e8ac309c60b841bc8395072217640f7853e805f00442fa88e3006a16940c6864d005e00c4005816700960d1429f404b8bea16940c6864d005e00c40058167005a003c025837300ca0e440bd404b8bea1694326819111c600b42ae856113e20b9c0fe83430bb100c600888e3005a00d42d2831907820eec29f85610bb207f4160402f802217d42d2818d0c9a0a5c471802d04e200bc025809f0322106c01884e301521d24335818e806300b42d2855d10c600c2025c5f50b4a0634326807b056d00c61dc82c0805f238c01a80110a7e06342198a24805b003c2ba802d006217cc01785cb02d2055440f8908806300440168271045900b60168031144500662ff876d12d2239c26084ef0eee19cc3b588d70d9208e44b88197033e1ba40c5807f07ce053c0b186ab0d9e0174119846d00b60dfc4e0801902121152018c71709ca0442016c04b05b21c5c092856704e200d4007800311c61f044548893040222c40ed83df098217f4018809314e21dac3ba8777061e06041228991143619cc071815b051a0974016801a8097004406b402f8be600ba01ac96d026a16942b78035013e135c2ae804b01b618e41414035801e09fc29c852b006a057c08582d9000617f43b588d713220ef40a5879905b900d608f85a509ae15bc2ae810b006a254c0af8135043219440c182d90bfa1dac4c8800f0006224c1ef894c8307003c100415f89ae16942b7855d02be27a44a9415f827a04d42b785a50ca2086209ec011117500d62f9803d0a5600d209ac56f0531047e2b78088815f004445d889305b22a7c50f406d80220b2202bc8bf107e0a1402b88ab00da21a411c80af01620b7c42a40af917e20fc08b819303aa02ba08bc5ff0509) (ReplayFast.packedGroup 6 0x18404f80d480ef012c000811100da00d401f80f9007e05cc0148039005d012e4c188dd0095013e0ec8077009e06e203bc1d90296018451a85e909c625ec0c14005800a0b6c095405989820162025c00100da05cc0398029009610cc02fc1ef02be0fda025c2d90042278a014c44100f900860b9848302fa04540a64003801205e2000c06d000600040258869050a074443c88ab110e0a2c08b84290eda1dd450e896b143626dc51f8113050a221c21487c510d205cc0108029107e120c0bb80b50145012e0008003009601dc03683fd091205e414f80350516264c02f81450f0a1e0c3c580c70dc20654339809b016e1c2406c40779462012a010c173032607d414880c28003000c03680a5000221a402b807711720a14216888702ee180c3ba8a1b02b21dac46b876d12d622ac3e28239147e238445984c100fe02b4010810701ee06da010c42d0c061db44b480e50916031437b804d0ada02d423780bb004101de000800300ae0294036807710d102563e282cf0492025400d40ad88da016a04ac20b011a081c0914077850a10b4301876d12d2221c45588c102ee1dd450d81590eee19cc3b588d712d61f1411c8077012a085c083804d036e03d406780c080ef0a1445584c3085a180c3b582390d660f9c3b6857712d2221c46081770eea286c0ac87c5089a112c00683d500ee142405c80f5009a02d405640b989861dac11c86b30eda25a446087770ce6235c167824901be1ea203bc887050a10b43018775143600341ea848b04721db44b488ab118205dc0ac876b11ae1dcc47980e50f8a22cc010807f002602d43d48157067d0006001806d014a000405c802700ee10dc01a857111ba08e43c1806b03b2041407d80a880f718cc14b81368003029403680b900f6009c00a80930222035c07280350216237411c87850f0e1e2c36b8673008a0004178835d07aa11b41c740d7814a02e403bc06d006a01ec06b802f02ee122404c810b11ba08e406380cf01ce1e143c4878b05261b5c3708a1b0ce601dc08380c1859e293c04640b992c21224052c00300da05cc014848300e6012c45c8869050a1f1402b88ab085a180c50c81770eda1dd44b48a1b1182028c0f8813104722872025c00300da05cc01480730906012c04c807b006a009c00a8093022202e43c287890dce1a8450d80a501ae030401740a582e60292060c1770976030407780b103e20fec05182ed033e13ca060c3370fa902e60858632814b063c0c940a3896e0e14092404b82e6012c20e80d700fb063c1fb404b800601b40b980290906278a014c16502fa060421b80a305220fea001c06d01c6000c014804b10d20a1443c88ab112a276c145876d02260ec2025c029000601b4025857100fa00d401f802702f2047c11d828b053e1f440ae8783138e041203ec0290006038c300876b1262038449b404b800601b4014816901c618043b5893102de1db435b8129132500a600180e300da05cc039804b10d20a143e281d110f222e4455889513b60a2c261829d0eda1dd447d8a71143a25a44b586b70172286c176829107c626dc2768181032e15a424181f1005101ce0b98072809705cc001806d00fa012c052803502f2047c145829f0fa21e0c03786b70b06042406080ff02b50296001817300fa012c07186010ed624c4052816107f50296060858300dd000e00181730e6a02940938285110e22544ed876b13221e6445985a309ba218a093c73503b207540b980e300da049c01a803f004e047c0828210824f05cc4cf8937052e04ca052c0030e6a07b40b9846b01c601b40528869050a1f1445c88ab110e22544ed84c3028e0f7c115876d0eea08f411f86c914361b0422884b7024e05aa052c00302e601b40528035007e044407cc11f04210296001817f02e5000e039800280bf017c08c86d2811f03e408d81b8800701b40478285006a00fc088811f0422000a047c0e300da18043b6876b0eea25a44b589911436061443487c5117222ac4438895098623040018147042e154c1ef822b011e0294405810d00ba0a540f888ab13da21520c7c0c102990616001817f81c628aa001c14d022a000c1fd83f30182012a0b7c85910b6215c2128499057505a61428035007e05e4088823b05c904a624c886d0bf20a2c14f86b1089a04a20b3c85b093209ba0b2c6c70301058614883b50301057e051800282b7000c1fd415987a6121c25d407d80fa0fda078c4890c5d000e00180f102f905362c186268103051c25a407d818602041f9402181ae18143ba89630042286c244848b090e01f4455883f116605dc00680e901de032c19980131471051e24284891129037e103876b11ae1db44b48147029e037c0d2856905ee08ca0a4c8ab03b622ca05bc01d016d050e24580c481eb0a8407a41298c4a09e4436412588e201e4397411d82ce0602082c4bf01a2157a07cc11501f21dfc08e40f982b6138c2ae40ab899a02ac265810c81571334287850d036202aa033c55d10c603e4033402b87be10843488085044209d434a82c4802b0054142802b004e274409e4103890605a425a8161079e049200ac02b004e00542b3862b01261a34054802d0022042c47b40158056009c09e8015047200d2080c2b112aa0312019c533006503f60b4815f001500ae09e8567005601ba061c18102ca000a040c0f10f22))) (q (ReplayFast.packedGroup 6 0xa5c00a82828007000c00f400180020622016c00102a500ae00081f6805300043e04027800222da010c0010105007e000813c803b000441e401980022212008c0011125001e0008852800b000443b4003800222a4000800311620004003800f098204e404580030bfe1db43b9877712d225ac47986730d4622dc00588c10bca001414a8175003e0934168819d032e004411940058002022c2ff84c1001e002c1ef85e50eda25a445b88c10eee19cc3b988f30ea61b244b5876b000a00642b4805d029e065c0d784cd0a8a1a12002c28b136e007c0cb8005029e02fc2b4805c800f000c0038017800222c2003c001000617fc3b689690d4622fc0008867000217fc3b589310ee623cc07584c1043626443b6896b12d20ac40628021003a224c00b877d07c20f8c0038162804317fc3b589310ee623cc07584c104360ac404686cb018a1bdc04887770ce61db44b5896900a2014c14a8175041206745098925049a15b401382d5112d00762ff876b12621dcc47980eb0982086c15880c50d261ddc339876d12d625a400e8293033e28ec18485df047e083c04b401d8bfe1dac498877311e603ac260821b056203143b68969009a0d3402d83fd0bfe1dac498877311e6130410d88d70eda1fe42f282a50c62029c4e2401789821ba4405823f000222fc3e0889305b202bc11081aa800f000426087c1047a065c2a88a3f049a2444278812d000d00460a786ce8007000c008400b8ff21db2001c001000604e41e68141000204e40078289079a214c2ff876d12d213c44b5876b116e03cc2b585690f82022c03c805d0d2e1bec11c890f0aee1acc05082f3029e06942174003800222fc00088a90002000c00488770046005c079828900521c5c0bd81150daa002a00bc0010bfe1ddc339877514361dac46b89310eda25ac4b4800910ee0f3442987c1002e159c0108885036600a445b856903fe243c034801d020209240b6402989ba168c19e806702f6002a010c00100660082011c00104c100860a980010a6610cc0aa8357123a0774117810280070044001801b800222fa001c001003603cc2ff85e10bc6130c001401b8002005c3e083cd0bfe01943b6876b0eea1ddc139896912d61b244988a1b0ce6084c0118029003605d40108489097212dc0428429006d00a600081ff03f1008e029838b071a0e0427887070bc2131c262815108ae1aac04e810c8037000410987c100aa006c0eb869f038d0086097813104a5005e0008866802b045438b808e80230004454400587ca0f9c0b1813b02d60014023400b81fa04740be811b001500362458075096d0016243814280070a943b6876b0dd2130449888d7042628f40f9400194b2000c000828500da00d4008802d00e608e416180a880070004142809300220004016806d006a061c054400194b200042be828f000600840368015055604643b58601004604d2001c0010afa0a3c00a80210022000400185ff0ee61dac3ba88f311ae258c50d80290f8a221c4598057085205dc0ac800d047201fc0158005012201c400b80aa805702cc06580e8801b00040088015000600a402b857d001a1b1450c400d802200a445980010042005400185ff0eea286c443842900ae1f143bb867312c61dac46b877311e61db424584c902ee05644b5823900fe062c378808d07ce112c009800d0a220f5419980ef016a006c14989c90ce900a62ff876b1262237400a40038afa0b640a386030ed624c44c88003005200ac2be807a8053000c16c86030ed624c40a3807b1165000e16c86030ed626444988147000600a4031802b910e1e6444a4029911e28a4440400385b2180c3ba8a1b0ed624c40a388b3115a21fc44682b101e2165410b8003010a1e7c0f6806a804f08f40904021800201b42be8089002a28ac4344015800215f4037401188f6000652c8000800b0a8c06789c4800705d4237804880030044000806d0555000603680010022000a000c98311ba2784000800502e610cc1fb801102fa2acc087814c800b01b40088001065a0b64300876d0ed625ac4988991002a059c49b80f10f4624f410a862d0d921f44109886d080a0f7c34a880b000a0164015401580da0b64300876d00221dac49886b702e6264c24181c903ce05f414f862880230004036801110d20a1408b801500ae0084014846b0e6a28642418027009e22e2014c011050a005402b842d000210cc0f7862707ee053417682f50ace02f40218148804f05dc21987770ce61db44b58969050a22ac3e284830916121c1ab88b3015a230404a823903d203d42bb86f100620a54026402180e600e200ac06d002222ac08b87751436258c3b589910eda1b244b5828510d2000416c8895002a008445c8147112a0a1420283df0f8a0cb43dc82390882078c51f846b009202040ba83a701ba0df4228402187be22ac26187f8802b225414282d90f8a01b44348173004200a441f81770472034c51f817101450046000806d0096009c017801100e612241578571005a01ec3c18433006a07a40544011800200bc025806d022200e424489930f0a1e2c36b86e10ce612240498015006a026408582490472031c3fe81a9008a03241f3891d005a00440d7816b04ed00e6219806d02e600a402f402f8096009c0368035000200fc08f807700e60f7c2b88039035200bc25f80d10882) (q (ReplayFast.packedGroup 3 0x1e0018005000213545114001800a04e4007800105b218040458011004e005c1ef84c9001500060028139001e022c00185f5001200a4013802b002e00b400e84c90c02002c3b987750bca0f9c1f288f312c6000400c818d001a11b42378007035a0094217400d8c021dd450d89630ed6235c3b988f3001a03b400985108003033400080b10081000629c8433019a0bf401d813f06b20f6c0004009800a17d409c800f004e005c0038239035a17fc3b9876b11e6235c19f8267060603244d04005803e000c00280870045001600f801b0012001400185ff00421dac4988015002e270c013401581b6163431786310912) (ReplayFast.packedGroup 1 0xda007c002808b000600042d585f3007a0c0c00382d90c021dac4c884050021))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h28 h32 h48 h52 h56 h58 h59 h61 h62 h64 h82 h84 h89 h91 h94 h96 h105 h106 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3982 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1105 u82 82) u94 94),Z2185,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z312 71),Z4108,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R Z2379 u112 112),Z3376⟩,⟨Z584,Z1742,(R (R Z2589 u82 82) u122 122),Z3656⟩,⟨(R u1 Z800 1),(R u6 Z1915 6),(R u120 Z2792 120),Z3881⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4011 u62 62),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1150 71),(R u48 Z2229 48),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z377 1),Z4139,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2419,Z3434⟩,⟨(R Z628 u69 69),Z1786,Z2642,Z3719⟩,⟨Z868,Z1952,(R Z2831 u56 56),Z3908⟩⟩,⟨⟨⟨Z141,(R Z4032 u84 84),Z141,Z141⟩,(R u57 (R u27 Z1229 27) 57),(R u106 Z2264 106),Z3256⟩,⟨(R u106 Z460 106),(R Z1586 u91 91),(R u57 Z2490 57),Z3512⟩,⟨(R Z682 u94 94),Z1828,Z2700,Z3778⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1997 71),Z2858,(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4057,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u27 Z1339 27),Z2317,Z3321⟩,⟨(R Z525 u91 91),(R u65 Z1673 65),(R u121 Z2529 121),Z3575⟩,⟨(R u71 Z723 71),Z1869,(R Z2750 u125 125),Z3830⟩,⟨Z1048,(R u57 Z2078 57),(R u57 Z2926 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1118 7),(R Z2194 u59 59),Z3086⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4123,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1480 u89 89) u125 125),(R u48 Z2385 48),Z3384⟩,⟨(R Z601 u5 5),Z1751,Z2594,Z3670⟩,⟨Z814,(R u6 Z1923 6),Z2797,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4015 u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1156 71),(R u48 Z2240 48),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u65 Z396 65),(R Z4151 u62 62),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1544 32),Z2424,Z3443⟩,⟨(R u6 Z641 6),Z1797,Z2646,Z3727⟩,⟨(R u27 Z903 27),(R u7 Z1967 7),(R u120 Z2836 120),Z3916⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4039 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 Z1235 57),Z2276,(R Z3260 u125 125)⟩,⟨Z474,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2499 57),Z3542⟩,⟨(R u7 Z694 7),Z1837,Z2713,Z3786⟩,⟨Z1019,(R u71 Z2003 71),(R u120 Z2892 120),Z3940⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4062,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2328 u105 105) u125 125),Z3328⟩,⟨(R Z550 u28 28),(R u65 Z1685 65),Z2541,Z3591⟩,⟨(R u71 Z730 71),Z1881,Z2759,Z3854⟩,⟨(R Z1055 u69 69),(R Z2086 u42 42),(R u121 Z2936 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1127 7),Z2214,Z3096⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4129,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1487,(R u48 Z2389 48),Z3412⟩,⟨Z612,Z1763,(R (R Z2618 u52 52) u59 59),Z3690⟩,⟨(R (R Z840 u82 82) u89 89),(R u70 Z1935 70),Z2818,Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1174 32),(R Z2247 u42 42),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z421,(R Z4156 u62 62),Z421,Z421⟩,(R u27 Z1553 27),(R Z2432 u112 112),Z3456⟩,⟨(R u6 Z653 6),Z1804,(R u120 Z2678 120),Z3756⟩,⟨(R u27 Z916 27),(R u7 Z1974 7),(R u120 Z2840 120),Z3922⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4045 u84 84),(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1293 u28 28) u58 58),(R Z2297 u61 61),(R u120 Z3292 120)⟩,⟨Z481,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2506 57),Z3550⟩,⟨(R u7 Z701 7),Z1847,Z2730,Z3792⟩,⟨Z1032,(R u48 Z2013 48),(R u120 Z2903 120),Z3944⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4084,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R (R Z2354 u42 42) u62 62),Z3337⟩,⟨Z555,Z1705,(R (R Z2565 u52 52) u58 58),Z3615⟩,⟨(R u32 Z751 32),Z1889,(R u120 Z2781 120),Z3861⟩,⟨(R u6 Z1063 6),(R u106 Z2161 106),(R u121 Z3028 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R Z2220 u105 105),(R Z3100 u122 122)⟩,⟨⟨Z368,Z4134,Z368,Z368⟩,(R u32 (R u27 Z1535 27) 32),Z2394,Z3424⟩,⟨Z619,Z1777,Z2624,Z3699⟩,⟨Z856,(R u70 Z1944 70),Z2823,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4027,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 (R u27 Z1220 27) 57),Z2257,Z3244⟩,⟨⟨(R Z446 u42 42),Z4161,(R Z446 u42 42),(R Z446 u42 42)⟩,(R (R Z1582 u91 91) u96 96),(R (R u48 Z2459 48) u64 64),Z3488⟩,⟨(R u70 Z668 70),(R Z1820 u52 52),(R u120 Z2685 120),Z3763⟩,⟨(R (R Z949 u84 84) u91 91),(R u71 Z1988 71),Z2846,Z3928⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4051,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R Z2302 u61 61),Z3317⟩,⟨Z496,(R u1 Z1649 1),(R u121 Z2522 121),Z3568⟩,⟨Z709,Z1851,Z2742,Z3817⟩,⟨Z1039,(R u120 Z2043 120),(R u120 Z2908 120),Z3948⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4089,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1451 u61 61),Z2363,Z3355⟩,⟨Z577,(R u106 Z1727 106),Z2570,Z3633⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1900 u69 69),Z2787,Z3866⟩,⟨(R u6 Z1074 6),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R Z3050 u91 91),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,Z2188,(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z313 71),Z4110,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2382,Z3378⟩,⟨Z590,Z1746,(R (R Z2591 u82 82) u122 122),Z3658⟩,⟨(R u1 Z804 1),(R u6 Z1918 6),(R u120 Z2793 120),Z3882⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4012 u62 62),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1152 71),(R u48 Z2230 48),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z379 1),Z4147,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2420,Z3436⟩,⟨(R Z631 u69 69),Z1789,Z2643,Z3721⟩,⟨Z898,Z1958,(R u120 Z2833 120),Z3911⟩⟩,⟨⟨⟨Z161,(R Z4034 u84 84),Z161,Z161⟩,(R u57 (R u27 Z1231 27) 57),(R u106 Z2265 106),Z3257⟩,⟨(R u106 Z463 106),(R u32 Z1589 32),(R u57 Z2493 57),Z3515⟩,⟨Z686,Z1830,Z2703,Z3780⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1999 71),(R u120 Z2886 120),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4058,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2323 u105 105) u125 125),Z3323⟩,⟨(R Z526 u91 91),(R u65 Z1676 65),(R u121 Z2531 121),Z3577⟩,⟨(R u71 Z726 71),(R Z1874 u5 5),(R Z2751 u125 125),Z3833⟩,⟨(R Z1051 u69 69),(R u57 Z2080 57),(R u57 Z2927 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1120 7),(R Z2195 u59 59),Z3087⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4125,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1482 32),(R u48 Z2386 48),Z3385⟩,⟨(R Z602 u5 5),Z1752,Z2613,Z3675⟩,⟨(R u65 Z830 65),(R u6 Z1924 6),Z2804,Z3886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4016,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1158,(R u48 Z2241 48),Z3211⟩,⟨⟨(R u65 Z399 65),Z4152,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u27 Z1547 27),Z2425,Z3445⟩,⟨(R u6 Z642 6),Z1798,(R u120 Z2674 120),Z3733⟩,⟨Z905,(R u7 Z1968 7),(R u120 Z2837 120),Z3919⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4041 u84 84),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1269,Z2277,(R Z3261 u125 125)⟩,⟨(R u27 Z477 27),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2502 57),Z3545⟩,⟨(R u7 Z695 7),Z1839,(R Z2721 u61 61),Z3787⟩,⟨Z1022,(R u71 Z2004 71),(R u120 Z2896 120),Z3941⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4078,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1417,Z2329,Z3331⟩,⟨(R Z551 u28 28),(R Z1687 u105 105),Z2560,Z3593⟩,⟨(R u71 Z732 71),Z1883,Z2760,Z3858⟩,⟨(R Z1056 u69 69),(R u106 Z2154 106),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1129 7),(R Z2217 u105 105),Z3097⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4130 u62 62),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1492 32),(R u48 Z2390 48),Z3413⟩,⟨Z613,Z1769,(R (R Z2619 u52 52) u59 59),Z3691⟩,⟨Z847,(R u70 Z1938 70),Z2819,Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1186 u56 56),(R u106 Z2251 106),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z424,Z4157,Z424,Z424⟩,Z1575,(R Z2433 u112 112),Z3467⟩,⟨Z656,Z1806,(R u120 Z2679 120),Z3758⟩,⟨Z921,(R u7 Z1976 7),(R u120 Z2841 120),Z3925⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z4046 u62 62) u84 84),(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1295 u28 28) u58 58),(R Z2299 u61 61),(R u120 Z3295 120)⟩,⟨(R u27 Z484 27),Z1640,Z2511,Z3563⟩,⟨(R u7 Z703 7),Z1848,Z2732,Z3803⟩,⟨Z1034,(R u48 Z2016 48),(R u120 Z2904 120),(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4085,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1428,(R u106 Z2360 106),Z3339⟩,⟨Z574,(R Z1715 u42 42),(R Z2566 u58 58),Z3616⟩,⟨(R u48 Z752 48),Z1890,(R u120 Z2782 120),Z3862⟩,⟨(R u6 Z1069 6),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u121 Z3036 121),(R Z3975 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4006,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),(R Z2222 u105 105),(R Z3101 u122 122)⟩,⟨⟨(R u1 Z370 1),Z4135,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1536 32),Z2396,Z3425⟩,⟨Z622,Z1778,Z2625,Z3701⟩,⟨Z858,(R u70 Z1947 70),Z2824,(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4029,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1223 57),Z2258,Z3247⟩,⟨⟨(R u106 Z451 106),(R Z4165 u62 62),(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R Z1583 u91 91) u96 96),(R (R u48 Z2460 48) u64 64),Z3501⟩,⟨(R u70 Z670 70),(R Z1823 u52 52),Z2687,Z3773⟩,⟨Z952,(R u71 Z1991 71),Z2847,Z3930⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4053,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2304,Z3318⟩,⟨Z504,(R u1 Z1653 1),(R u121 Z2523 121),Z3570⟩,⟨(R u71 Z714 71),Z1852,Z2745,Z3821⟩,⟨Z1041,(R u120 Z2049 120),(R u120 Z2909 120),Z3952⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4103,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1453 u61 61),Z2365,Z3372⟩,⟨Z578,(R u106 Z1730 106),Z2573,Z3635⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1901 u69 69),Z2788,Z3868⟩,⟨(R u6 Z1077 6),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3052,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3984,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1113 7),(R Z2191 u59 59),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4111 u62 62),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1478 u94 94) u125 125),(R u48 Z2383 48),Z3380⟩,⟨Z596,Z1748,(R (R Z2592 u82 82) u122 122),Z3665⟩,⟨(R u1 Z806 1),(R u6 Z1920 6),(R u120 Z2794 120),Z3883⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4013,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),Z2231,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z382 1),Z4148,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2421,Z3437⟩,⟨Z633,Z1794,Z2644,Z3722⟩,⟨(R u27 Z900 27),(R u7 Z1962 7),(R u120 Z2834 120),Z3912⟩⟩,⟨⟨⟨Z162,(R Z4036 u84 84),Z162,Z162⟩,(R u57 (R u27 Z1232 27) 57),Z2269,(R Z3258 u125 125)⟩,⟨(R u106 Z466 106),(R u32 Z1590 32),(R u57 Z2496 57),Z3517⟩,⟨(R u7 Z688 7),Z1833,Z2704,Z3783⟩,⟨Z1004,(R u71 Z2000 71),(R u120 Z2887 120),Z3937⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4060,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3325⟩,⟨Z527,(R u65 Z1679 65),(R u121 Z2532 121),Z3578⟩,⟨(R u71 Z727 71),(R Z1875 u5 5),(R Z2752 u125 125),Z3835⟩,⟨(R Z1053 u69 69),(R u57 Z2081 57),(R u57 Z2928 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1122 7),Z2201,Z3088⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4126,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1484 32),(R u48 Z2387 48),Z3388⟩,⟨Z609,Z1754,(R (R Z2615 u52 52) u59 59),Z3677⟩,⟨(R u65 Z834 65),(R u6 Z1925 6),Z2806,Z3896⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4018,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1163,(R u48 Z2242 48),Z3231⟩,⟨⟨(R u65 Z405 65),Z4153,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1549,Z2427,Z3446⟩,⟨(R u6 Z650 6),Z1799,Z2675,Z3735⟩,⟨(R u27 Z907 27),(R u7 Z1971 7),(R u120 Z2838 120),Z3920⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4042 u84 84),(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1291 u28 28) u58 58),Z2289,(R Z3263 u125 125)⟩,⟨Z478,(R (R u32 Z1611 32) u64 64),(R u57 Z2503 57),Z3546⟩,⟨(R u7 Z697 7),Z1841,(R Z2726 u61 61),Z3789⟩,⟨(R Z1027 u5 5),Z2005,(R u120 Z2900 120),Z3942⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4080,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),(R u48 Z2331 48),Z3333⟩,⟨(R Z552 u28 28),Z1693,(R (R Z2562 u52 52) u58 58),Z3613⟩,⟨Z739,Z1884,(R (R Z2777 u56 56) u62 62),Z3859⟩,⟨Z1057,(R u106 Z2156 106),(R u121 Z3026 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1130 7),(R Z2218 u105 105),Z3098⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4131,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1493 32),(R u48 Z2392 48),Z3415⟩,⟨Z616,Z1773,Z2621,Z3696⟩,⟨Z849,(R u70 Z1940 70),Z2820,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4025,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 Z1193 120),(R u106 Z2252 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z433,Z4159,Z433,Z433⟩,Z1576,(R (R u48 Z2456 48) u64 64),Z3477⟩,⟨(R u70 Z661 70),Z1810,Z2681,Z3760⟩,⟨Z937,(R u7 Z1977 7),Z2843,Z3926⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4047 u84 84),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R Z2300 u61 61),(R u120 Z3301 120)⟩,⟨(R u27 Z490 27),(R u1 Z1644 1),(R u121 Z2516 121),Z3564⟩,⟨(R u7 Z704 7),Z1849,Z2733,Z3806⟩,⟨Z1035,(R u48 Z2022 48),(R u120 Z2906 120),(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4087,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1440,(R u106 Z2361 106),Z3341⟩,⟨Z575,(R u106 Z1721 106),(R (R Z2567 u52 52) u58 58),Z3619⟩,⟨(R u48 (R u32 Z755 32) 48),Z1892,(R u120 Z2783 120),Z3863⟩,⟨(R u6 Z1071 6),(R u106 (R Z2165 u105 105) 106),(R u121 Z3037 121),(R Z3976 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1144 71),Z2223,(R Z3102 u122 122)⟩,⟨⟨(R u1 Z373 1),Z4137,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1537 32),Z2398,Z3432⟩,⟨Z625,Z1780,Z2630,Z3716⟩,⟨Z860,(R u70 Z1949 70),(R Z2829 u56 56),(R Z3906 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1225 57),Z2259,Z3254⟩,⟨⟨(R u106 Z454 106),Z4166,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1584 u96 96),(R (R u48 Z2461 48) u64 64),Z3508⟩,⟨(R u70 Z674 70),(R Z1824 u52 52),(R u120 Z2690 120),Z3775⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1993 71),Z2849,Z3933⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4054,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u27 Z1334 27),Z2306,Z3319⟩,⟨Z507,(R u1 Z1656 1),(R u121 Z2525 121),Z3572⟩,⟨(R u71 Z720 71),Z1860,(R Z2747 u125 125),Z3823⟩,⟨Z1043,(R Z2059 u112 112),(R u120 Z2910 120),Z3956⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4104,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1454 u61 61),(R u106 Z2372 106),Z3373⟩,⟨Z579,(R u106 Z1733 106),Z2579,Z3645⟩,⟨(R u1 Z795 1),(R u6 Z1909 6),(R u120 Z2790 120),Z3875⟩,⟨(R u70 Z1086 70),Z2170,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3988,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1116 7),(R Z2193 u59 59),Z3083⟩,⟨⟨Z315,Z4112,Z315,Z315⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u48 Z2384 48),Z3382⟩,⟨Z599,Z1749,(R (R Z2593 u82 82) u122 122),Z3666⟩,⟨(R u1 Z811 1),(R u6 Z1921 6),Z2796,Z3884⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4014,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1155 71),Z2232,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z383 1),Z4150,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1543 32),Z2422,Z3439⟩,⟨(R u6 Z635 6),Z1795,Z2645,Z3724⟩,⟨Z902,(R u7 Z1965 7),(R u120 Z2835 120),Z3915⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4038 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u57 Z1234 57),(R Z2274 u112 112),(R Z3259 u125 125)⟩,⟨Z468,(R u32 Z1595 32),(R u57 Z2497 57),Z3522⟩,⟨(R u7 Z691 7),Z1836,Z2710,Z3784⟩,⟨Z1013,(R u71 Z2002 71),(R u120 Z2890 120),Z3938⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4061 u62 62),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2327 u105 105) u125 125),Z3327⟩,⟨Z528,(R u65 Z1682 65),Z2537,Z3579⟩,⟨(R u71 Z729 71),Z1880,Z2753,Z3837⟩,⟨(R Z1054 u69 69),(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1126 7),Z2206,Z3095⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4127,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1486,(R u48 Z2388 48),Z3390⟩,⟨Z610,Z1760,(R (R Z2616 u52 52) u59 59),Z3689⟩,⟨(R u65 Z837 65),Z1926,Z2817,Z3897⟩⟩,⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R u32 Z1168 32),Z2243,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4155,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u27 Z1552 27),(R Z2430 u112 112),Z3454⟩,⟨(R u6 Z651 6),Z1803,Z2676,Z3746⟩,⟨(R u27 Z913 27),(R u7 Z1973 7),(R u120 Z2839 120),Z3921⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4043 u84 84),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1292 u28 28) u58 58),Z2294,Z3291⟩,⟨(R u27 Z480 27),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2505 57),Z3547⟩,⟨(R u7 Z700 7),Z1846,Z2729,Z3791⟩,⟨Z1031,Z2011,(R u120 Z2902 120),Z3943⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4083,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R u48 Z2333 48),Z3335⟩,⟨(R Z553 u28 28),Z1696,(R (R Z2563 u52 52) u58 58),Z3614⟩,⟨(R u48 (R u32 Z749 32) 48),Z1886,(R u120 Z2780 120),Z3860⟩,⟨(R u6 Z1060 6),(R u106 Z2158 106),(R u121 Z3027 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,(R Z2219 u105 105),(R Z3099 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4133,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1534,Z2393,Z3417⟩,⟨Z618,Z1775,Z2623,Z3697⟩,⟨Z854,(R u70 Z1941 70),Z2821,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1210 u84 84) u96 96),(R u106 Z2253 106),Z3243⟩,⟨⟨(R Z443 u42 42),(R Z4160 u62 62),(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R Z1581 u91 91) u96 96),(R (R u48 Z2458 48) u64 64),Z3483⟩,⟨(R u70 Z664 70),Z1812,(R u120 Z2684 120),Z3762⟩,⟨(R (R Z945 u84 84) u91 91),(R u7 Z1978 7),Z2845,Z3927⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4049,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R Z2301 u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨(R u27 Z493 27),(R u1 Z1647 1),(R u121 Z2519 121),Z3566⟩,⟨(R u7 Z706 7),Z1850,Z2738,Z3811⟩,⟨Z1037,(R Z2034 u56 56),(R u120 Z2907 120),Z3947⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4088 u62 62),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1450 u61 61),(R u106 Z2362 106),Z3352⟩,⟨Z576,(R u106 Z1724 106),Z2568,Z3620⟩,⟨(R u48 (R u32 Z758 32) 48),Z1895,Z2784,Z3864⟩,⟨(R u6 Z1073 6),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u121 Z3039 121),Z3977⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,(R u71 Z1148 71),(R u48 Z2228 48),Z3198⟩,⟨⟨(R u1 Z376 1),(R Z4138 u62 62),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1538 32),Z2401,Z3433⟩,⟨(R Z627 u69 69),Z1784,Z2641,Z3718⟩,⟨Z863,(R u70 Z1950 70),(R Z2830 u56 56),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4031,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1226 57),(R u106 Z2263 106),Z3255⟩,⟨⟨(R u106 Z457 106),(R Z4167 u62 62),(R u106 Z457 106),(R u106 Z457 106)⟩,(R (R Z1585 u91 91) u96 96),Z2488,Z3509⟩,⟨(R u70 Z677 70),(R Z1825 u52 52),(R Z2697 u84 84),Z3776⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1994 71),Z2850,Z3934⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4056,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u27 Z1336 27),Z2311,Z3320⟩,⟨(R Z521 u91 91),(R u65 Z1670 65),(R u121 Z2528 121),Z3574⟩,⟨(R u71 Z721 71),Z1866,(R Z2748 u125 125),Z3824⟩,⟨Z1045,(R u57 Z2076 57),(R u120 Z2911 120),Z3960⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4107,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1468,(R u106 Z2374 106),Z3375⟩,⟨Z580,(R u106 Z1736 106),(R Z2588 u122 122),Z3651⟩,⟨(R u1 Z798 1),(R u6 Z1912 6),(R u120 Z2791 120),Z3880⟩,⟨(R u70 Z1093 70),Z2183,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3981 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
