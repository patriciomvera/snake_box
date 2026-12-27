import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2473313 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132507192090855) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 3424627) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 135254830006422)) (node (node (lf 1695889) (lf 1153058410315186360) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 15436144742) (lf 1400875) (lf 1400875)) (lf 35738222010401) (lf 1826911)) (node (node (lf 711652314142883974) (lf 3326223) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (lf 14027382981) (lf 1892455)) (node (node (lf 12684861595) (lf 3547567) (lf 12684861595) (lf 12684861595)) (lf 11437260579666500304918) (lf 7449747535) (lf 131407546245291))) (node (node (node (lf 1597603) (lf 13577312605488510992464) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1089543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810909) (lf 16711884953)) (node (node (lf 1204243) (lf 140754468831420) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 12483436602) (lf 129205167022243) (lf 129205167022243)) (lf 141300197630113) (lf 1585318752055590944)) (node (node (lf 119309428007063) (lf 3391773) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (lf 972891882010476680) (lf 9076870068535266394278)) (node (node (lf 6375858207) (lf 3227987) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 1712209) (lf 68727060930667))) (node (node (node (lf 1237127) (lf 9445818464107210014896) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 14630469637) (lf 783718705347707014) (lf 783718705347707014)) (lf 139101174472861) (lf 999920078253801626)) (node (node (lf 1220629) (lf 141304157634800) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 15369789603)) (node (node (lf 50031738740763) (lf 3195179) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 136354072559706) (lf 417811) (lf 417811)) (lf 120410416439491) (lf 13282196226605860044840)) (node (node (lf 4362346525) (lf 3490145) (lf 4362346525) (lf 4362346525)) (lf 136901614280857) (lf 48933972369429) (lf 132507057873101))) (node (node (node (lf 1679505) (lf 2039929) (lf 1679505) (lf 1679505)) (node (lf 97318121824393) (lf 10201653272) (lf 97318121824393) (lf 97318121824393)) (lf 4362592303) (lf 8389369885)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 15369609413) (lf 13134568226422339960868)) (node (node (lf 981886983952629915) (lf 3473719) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101716973740197) (lf 138555109113976) (lf 101716973740197) (lf 101716973740197)) (lf 6241755205) (lf 15638241449)) (node (node (lf 87650737709102135901454371) (lf 3359083) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559987) (lf 120960776315028) (lf 8855504637150434525356)))) (node (node (node (node (lf 286739) (lf 132507192058031) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 3252619) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311931) (lf 66526426865689)) (node (node (lf 1433759) (lf 1153058409375531192) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 16107233392) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779502624) (lf 6376087631)) (node (node (lf 31338296188951) (lf 3211543) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737416605737) (lf 105565599039546) (lf 35737416605737) (lf 35737416605737)) (lf 14564335815) (lf 13208364209916567371814)) (node (node (lf 14832378013) (lf 3342661) (lf 14832378013) (lf 14832378013)) (lf 1396149973103722518) (lf 7449862223) (lf 131407411962059))) (node (node (node (lf 172037) (lf 13577312605488242360368) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 10200743941) (lf 2751782947) (lf 2751782947)) (lf 106115557187757) (lf 51133398278171)) (node (node (lf 5570207763) (lf 1153060608667254972) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 14228267092) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3457315) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084346957107568115856) (lf 138551351017536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044953874766004360) (lf 9076870067985174806694)) (node (node (lf 14966595743) (lf 3473749) (lf 14966595743) (lf 14966595743)) (lf 31339638497305) (lf 14027448525) (lf 59930565189677))) (node (node (node (lf 9739988966106397196292) (lf 9445818463007429755056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 15435874309) (lf 1384489) (lf 1384489)) (lf 9298023808194401697964) (lf 6241869909)) (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 15772442819)) (node (node (lf 10404369013426501148690) (lf 3178801) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12550824099) (lf 131956697071716) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 106113677910169) (lf 3375461) (lf 106113677910169) (lf 106113677910169)) (lf 136901614182553) (lf 48933972254741) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 8120893496) (lf 1417373) (lf 1417373)) (node (lf 97318121808009) (lf 12080701492) (lf 97318121808009) (lf 97318121808009)) (lf 4228341791) (lf 121510733455565)) (node (node (lf 7822122132367603810436) (lf 3227913) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 125355600674856) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 130307497681093)) (node (node (lf 1946378261) (lf 3391803) (lf 1946378261) (lf 1946378261)) (lf 101716973625493) (lf 13758980293) (lf 16712016041)) (node (node (lf 15235063971) (lf 3539307) (lf 15235063971) (lf 15235063971)) (lf 103916399648923) (lf 14967054535) (lf 1957999)))) (node (node (node (node (lf 1204357) (lf 1080995317913796782) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 16711885013)) (node (node (lf 139273) (lf 208915598639164) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 16912539772) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 122610177917086)) (node (node (lf 84628054252196339615170568) (lf 3408153) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14564253833) (lf 128108608643271)) (node (node (lf 8117414157133615939732) (lf 3162443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639465) (lf 16040730831) (lf 1071986469458690250))) (node (node (node (lf 1220741) (lf 141303419363561) (lf 1220741) (lf 1220741)) (node (lf 6912548903) (lf 12080021509) (lf 6912548903) (lf 6912548903)) (lf 103916399665309) (lf 12765561280206010400794)) (node (node (lf 5570256915) (lf 770110) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 15302008932) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 7181492323)) (node (node (lf 7969714099905612644488) (lf 3162407) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827363070096) (lf 128657088397396) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 12819095703) (lf 3359067) (lf 12819095703) (lf 12819095703)) (lf 66524816023593) (lf 1080978823360118928) (lf 62129722662957))) (node (node (node (lf 237585) (lf 203416228479026) (lf 237585) (lf 237585)) (node (lf 89464347826474012186542088) (lf 16107044869) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298023808193998979228) (lf 51133398294605)) (node (node (lf 83418980732527781374738436) (lf 3227907) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218149) (lf 119856968712216) (lf 15906218149) (lf 15906218149)) (lf 11953868503918561476612) (lf 59930162520101)) (node (node (lf 120407060603027) (lf 3391797) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 131956831289446) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398212802) (lf 16712016103)) (node (node (lf 864779649745617040) (lf 3506533) (lf 864779649745617040) (lf 864779649745617040)) (lf 1116998273120665752) (lf 12544182333624451366932) (lf 132507057823949))) (node (node (node (lf 253969) (lf 141303956299993) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 12886007872) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 139103053766813)) (node (node (lf 1237015) (lf 3260685) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 15503777987) (lf 130307766132901)) (node (node (lf 4093911069) (lf 3178813) (lf 4093911069) (lf 4093911069)) (lf 828761849185206420) (lf 14832771277) (lf 61030211084363)) (node (node (lf 12013887651) (lf 3375473) (lf 12013887651) (lf 12013887651)) (lf 105015911211163) (lf 16577716423) (lf 62129856897103)))) (node (node (node (node (lf 1335431) (lf 1974385) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311925) (lf 16711884953)) (node (node (lf 1187977) (lf 141304224653501) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 11275477032) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 6376071249)) (node (node (lf 101715094462613) (lf 3162395) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849709) (lf 138550948364346) (lf 132503030849709) (lf 132503030849709)) (lf 15638143173) (lf 131407143526567)) (node (node (lf 4228112411) (lf 3342667) (lf 4228112411) (lf 4228112411)) (lf 4362543129) (lf 14966972615) (lf 1062978719843958954))) (node (node (node (lf 188423) (lf 141303419347177) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 12885426181) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 121510733373595)) (node (node (lf 10403111059) (lf 141304224751857) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 5570617411) (lf 106993846205060452603936802)) (node (node (lf 7969822190145161560200) (lf 3424553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187619) (lf 125358956118106) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 66528037642341)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (lf 106115288703129) (lf 6107586627) (lf 68726792429613))) (node (node (node (lf 630813) (lf 16510632114) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 16912449541) (lf 101716168335525) (lf 101716168335525)) (lf 4362592315) (lf 6241820749)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 13134568226422340206660)) (node (node (lf 120409073901723) (lf 3522869) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 136355146301546) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755211) (lf 16175145189)) (node (node (lf 2885984291) (lf 3424615) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051482) (lf 121510599237781) (lf 139104127590605))) (node (node (node (lf 385055) (lf 141303956185305) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 14630838362) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015844126878) (lf 995415378645057692)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 13893165251) (lf 1062977070778040484)) (node (node (lf 6241624093) (lf 3408193) (lf 6241624093) (lf 6241624093)) (lf 4228325399) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 29139809902627) (lf 3482023) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221082) (lf 135254830153926) (lf 7449960527))))) (node (node (node (node (node (lf 155655) (lf 132507192090831) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 3473779) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 1777753)) (node (node (lf 1302663) (lf 1153058410315055288) (lf 1302663) (lf 1302663)) (node (lf 32438613270563) (lf 15704342535) (lf 32438613270563) (lf 32438613270563)) (lf 96716463925156082222497824) (lf 778331)) (node (node (lf 1253401) (lf 3178773) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 131953475846196) (lf 35737416622121) (lf 35737416622121)) (lf 14564253893) (lf 61029942616163)) (node (node (lf 14832345243) (lf 3178821) (lf 14832345243) (lf 14832345243)) (lf 1396149973103820838) (lf 6375989323) (lf 130307900334283))) (node (node (node (lf 873787397950718084) (lf 13577312605488510992432) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 1106053) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95507501207548606221221916) (lf 1794139)) (node (node (lf 1543675923) (lf 140754468700348) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 12885426193) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 1585318751787155488)) (node (node (lf 88520954912905) (lf 3178785) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 128655746220096) (lf 132503030833321) (lf 132503030833321)) (lf 1044949476048404616) (lf 8781695141208057757862)) (node (node (lf 10805829787) (lf 3375445) (lf 10805829787) (lf 10805829787)) (lf 35737953542185) (lf 7583965263) (lf 62129722712109))) (node (node (node (lf 1368199) (lf 8892402629997261095088) (lf 1368199) (lf 1368199)) (node (lf 1035920284480454790) (lf 14630821978) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139100905971885) (lf 120960977551514)) (node (node (lf 29138736029715) (lf 141304157634752) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 15772475619)) (node (node (lf 50031738707987) (lf 3244331) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 138553095848026) (lf 12550840499) (lf 12550840499)) (lf 129206509461699) (lf 132506789404901)) (node (node (lf 4362346521) (lf 3514795) (lf 4362346521) (lf 4362346521)) (lf 106115288604825) (lf 51132995625029) (lf 132507057873069))) (node (node (node (lf 1286277) (lf 66527500640313) (lf 1286277) (lf 1286277)) (node (lf 101716168335497) (lf 11274616839) (lf 101716168335497) (lf 101716168335497)) (lf 4362592287) (lf 68725718556749)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 105564391079976) (lf 7449468971) (lf 7449468971)) (lf 15369674949) (lf 130307766132963)) (node (node (lf 981886983818403986) (lf 3506487) (lf 981886983818403986) (lf 981886983818403986)) (lf 99517816152213) (lf 7315497029) (lf 16712081641)) (node (node (lf 11208532131) (lf 3391851) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 118761551593620) (lf 9298240007368015970476)))) (node (node (node (node (lf 548883) (lf 131407411994831) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 3449251) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 8120901657)) (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 16643981319) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238511067168) (lf 6376087583)) (node (node (lf 48932092846103) (lf 3227927) (lf 48932092846103) (lf 48932092846103)) (node (lf 62125695672361) (lf 116560715481146) (lf 62125695672361) (lf 62125695672361)) (lf 15638077639) (lf 13208337187768711561254)) (node (node (lf 12684861589) (lf 3211591) (lf 12684861589) (lf 12684861589)) (lf 1396149972701069334) (lf 14027448523) (lf 131407411962027))) (node (node (node (lf 303109) (lf 13577312604388730732592) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 10201636888) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187741) (lf 12765570287955625001034)) (node (node (lf 1812127763) (lf 7449862207) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 7181475939)) (node (node (lf 119307280490633) (lf 3178789) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855234388183685070992) (lf 119860995244116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 1908841)) (node (node (lf 10671579287) (lf 3490133) (lf 10671579287) (lf 10671579287)) (lf 66524279119913) (lf 132505178595533) (lf 68726792478797))) (node (node (node (lf 9740061023700435124228) (lf 811091) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 15436128358) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697948) (lf 6241869901)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 15772442787)) (node (node (lf 102815008792731) (lf 3211569) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 106113677893785) (lf 3391845) (lf 106113677893785) (lf 106113677893785)) (lf 864792845361676440) (lf 51132995510293) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 66527433523256) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 12482723847) (lf 128104984289445) (lf 128104984289445)) (lf 516143) (lf 139103053766869)) (node (node (lf 7822230218758660702340) (lf 3178765) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 1468216364241534982) (lf 130307497681061)) (node (node (lf 4093878299) (lf 3440955) (lf 4093878299) (lf 4093878299)) (lf 103915996881045) (lf 14832738507) (lf 9150666052579048063144)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 16577716441) (lf 62129856929895)))) (node (node (node (node (lf 1335429) (lf 1080995317913600174) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 14564368537)) (node (node (lf 270353) (lf 1711436585126035516) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 10200743953) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744817) (lf 6376104025)) (node (node (lf 84628054252200188107194376) (lf 3424537) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 91882494649641645491191824) (lf 128655343566906) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14564335813) (lf 135805726957799)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (lf 3825639449) (lf 13893198023) (lf 1071986469458690218))) (node (node (node (lf 1351813) (lf 132507192074417) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 12080685108) (lf 6912532515) (lf 6912532515)) (lf 139100906021045) (lf 12765570287405265141786)) (node (node (lf 10134659219) (lf 7382745150) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 15435874321) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 6913024067)) (node (node (lf 7969822190145161576596) (lf 3227943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (lf 12175328513094859710530) (lf 66528037642343)) (node (node (lf 14966579351) (lf 3391835) (lf 14966579351) (lf 14966579351)) (lf 66524816023577) (lf 6107603027) (lf 68727060930637))) (node (node (node (lf 368657) (lf 2023651) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 16107217008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1564735) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 3260675) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 13758931139) (lf 59930430971941)) (node (node (lf 120409073885339) (lf 3424565) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 136354877866086) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 136904835915945)) (node (node (lf 864779649611399312) (lf 3539301) (lf 864779649611399312) (lf 864779649611399312)) (lf 1531963) (lf 12544200348022960848916) (lf 132507057823917))) (node (node (node (lf 385041) (lf 141303956299961) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 14227767303) (lf 101716705222793) (lf 101716705222793)) (lf 105565935583406) (lf 139103053717709)) (node (node (lf 1677910035) (lf 3293453) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 1695943) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (lf 846776247694688404) (lf 15906513101) (lf 59930565173291)) (node (node (lf 15235113123) (lf 3408241) (lf 15235113123) (lf 15235113123)) (lf 102816351084699) (lf 14966907031) (lf 7584211023)))) (node (node (node (node (lf 1597575) (lf 62129856946281) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311917) (lf 16711885013)) (node (node (lf 1319057) (lf 141304224522429) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 12080021521) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 6376071201)) (node (node (lf 88520954929289) (lf 3195163) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 116561118134336) (lf 106114751783081) (lf 106114751783081)) (lf 15637979273) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (lf 8120705081) (lf 16040714439) (lf 1071985919098699946))) (node (node (node (lf 319495) (lf 141303419347153) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 12885991488) (lf 127004935774371) (lf 127004935774371)) (lf 106115557138589) (lf 122610245001371)) (node (node (lf 12013723795) (lf 141304224751809) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 15504023779)) (node (node (lf 1269787) (lf 3457321) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 126458467762266) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 2214846489) (lf 3375457) (lf 2214846489) (lf 2214846489)) (lf 136902151184565) (lf 6107586579) (lf 110016382146554406048989228))) (node (node (node (lf 9887797121271134814212) (lf 16712130791) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 16912523388) (lf 92919941079177) (lf 92919941079177)) (lf 4362592303) (lf 8389369941)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 13134568226422340206628)) (node (node (lf 120409073868947) (lf 3359031) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 138554169589866) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 132506789388457)) (node (node (lf 6644080675) (lf 3457383) (lf 6644080675) (lf 6644080675)) (lf 11584834534455803985946) (lf 119311307415701) (lf 139104127590573))) (node (node (node (lf 9961593105864873607174) (lf 141303956185273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 15301640199) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 1135028616763703452)) (node (node (lf 10268893331) (lf 3244303) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 119858847760436) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 1044961022799544484)) (node (node (lf 85837127663781805736280084) (lf 3440961) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228276263) (lf 8707854109071898132676) (lf 13355938164155175485482)) (node (node (lf 55528088969251) (lf 3539313) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 122060287819926) (lf 7449960495))))) (node (node (node (node (node (lf 286727) (lf 132507192090799) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 3506547) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 8120901717)) (node (node (lf 1433735) (lf 1121531562716496056) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 15704580202) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568176) (lf 778319)) (node (node (lf 13745439023113) (lf 3227925) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695688745) (lf 136351522422836) (lf 62125695688745) (lf 62125695688745)) (lf 15637995717) (lf 61029942616103)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (lf 1396149973103820822) (lf 6375989319) (lf 130307900334251))) (node (node (node (lf 1089541) (lf 111225344864161882050265136) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 1089553) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95509714830349899919622172) (lf 52233044189259)) (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 12886089792) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 1585317652275527712)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607917) (lf 131954281152576) (lf 132504104607917) (lf 132504104607917)) (lf 1044953874094915720) (lf 9076843046387410583718)) (node (node (lf 10805829783) (lf 3391829) (lf 10805829783) (lf 10805829783)) (lf 35737953542169) (lf 7583965261) (lf 68726792478821))) (node (node (node (lf 1630343) (lf 9445818464107209818288) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 15301640197) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 139100905971869) (lf 122060489179290)) (node (node (lf 46732801122323) (lf 141304157569216) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 1017924579749298371) (lf 15504007363)) (node (node (lf 10404224882845128286226) (lf 3260715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170915) (lf 126459138850916) (lf 12148170915) (lf 12148170915)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 87045020344130017658339344) (lf 3539297) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136902151184553) (lf 51132995624981) (lf 139104127639781))) (node (node (node (lf 1417349) (lf 8121024600) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 11275395112) (lf 128105521160359) (lf 128105521160359)) (lf 516155) (lf 68725718556701)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 128108474425541)) (node (node (lf 1286173) (lf 3522871) (lf 1286173) (lf 1286173)) (lf 103916265447589) (lf 7315628109) (lf 136905372803241)) (node (node (lf 11476967587) (lf 3441003) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 120960574849172) (lf 9298226494919463764140)))) (node (node (node (node (lf 548899) (lf 131407411994799) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 3187075) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 1549304248486494232)) (node (node (lf 1695919) (lf 208915598770268) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 16644104312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208974138999439392) (lf 14967070927)) (node (node (lf 18143619751945) (lf 3277079) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446957) (lf 119859250413626) (lf 62126769446957) (lf 62126769446957)) (lf 14027382921) (lf 13208364209916567142438)) (node (node (lf 14832345237) (lf 3227975) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 14027448519) (lf 131407411765419))) (node (node (node (lf 565253) (lf 132507192107241) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 11274616837) (lf 3154452519) (lf 3154452519)) (lf 139101174472891) (lf 12765570287955625000986)) (node (node (lf 5570224147) (lf 901214) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 6778806339)) (node (node (lf 119309428007061) (lf 3227941) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 125358553464916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979623499) (lf 62129454243941)) (node (node (lf 12819095707) (lf 3539285) (lf 12819095707) (lf 12819095707)) (lf 66524279119897) (lf 16174948559) (lf 68726792478765))) (node (node (node (lf 11342651529) (lf 811059) (lf 11342651529) (lf 11342651529)) (node (lf 89462576903014139050622984) (lf 15704342533) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808194401632412) (lf 8389369947)) (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 105563317338136) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 8634112179769926238370)) (node (node (lf 120407194837147) (lf 3309873) (lf 120407194837147) (lf 120407194837147)) (node (lf 837768498751226002) (lf 138553766936676) (lf 837768498751226002) (lf 837768498751226002)) (lf 1053962173398221003) (lf 16175145191)) (node (node (lf 725166411895472272) (lf 3424613) (lf 725166411895472272) (lf 725166411895472272)) (lf 1116998273120764072) (lf 12544200349672429731908) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 66527433523256) (lf 1679533) (lf 1679533)) (node (lf 101716168319113) (lf 12483354682) (lf 101716168319113) (lf 101716168319113)) (lf 516127) (lf 121510733455517)) (node (node (lf 7822230220957683957892) (lf 3195149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 13893165251) (lf 125909316706469)) (node (node (lf 6241361947) (lf 3473723) (lf 6241361947) (lf 6241361947)) (lf 846777897163571364) (lf 15906480331) (lf 1925227)) (node (node (lf 12013854883) (lf 3342701) (lf 12013854883) (lf 12013854883)) (lf 105015911276715) (lf 14967054487) (lf 7584211051)))) (node (node (node (node (lf 1597573) (lf 1080995317645164718) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977645) (lf 2040025)) (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 10201735192) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 6376104017)) (node (node (lf 88520954929301) (lf 3490073) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 131953878499386) (lf 97318524526761) (lf 97318524526761)) (lf 15638077637) (lf 135805324288167)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (lf 8120639541) (lf 14966972619) (lf 8781713157805590528170))) (node (node (node (lf 1613957) (lf 141303419363537) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 12482723845) (lf 6912598055) (lf 6912598055)) (lf 139100906021037) (lf 122610379350219)) (node (node (lf 10403094675) (lf 7382745150) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 15436226662) (lf 3288703013) (lf 3288703013)) (lf 5570601027) (lf 6913024035)) (node (node (lf 7969822186296669536392) (lf 3375401) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 434227) (lf 136353669906516) (lf 434227) (lf 434227)) (lf 113813212455107) (lf 62129454243881)) (node (node (lf 14966841503) (lf 3440987) (lf 14966841503) (lf 14966841503)) (lf 66524279021593) (lf 5704933443) (lf 68727060930605))) (node (node (node (lf 630801) (lf 2023603) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 16643981317) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4362592315) (lf 68725718605901)) (node (node (lf 99516071190675) (lf 3326211) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 126454038577176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295802051) (lf 57731139018789)) (node (node (lf 102815008776339) (lf 3473717) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 138553901154406) (lf 33538930286613) (lf 33538930286613)) (lf 5436448843) (lf 15638257833)) (node (node (lf 1335331) (lf 3359079) (lf 1335331) (lf 1335331)) (lf 34638576115755) (lf 12544200349672429617172) (lf 139104396091597))) (node (node (node (lf 647185) (lf 136905775456441) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 14228185172) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105565935583390) (lf 139103053717661)) (node (node (lf 2080579607) (lf 3326221) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 15503843527) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3350935) (lf 4093878293) (lf 4093878293)) (lf 846777897163456660) (lf 14832738501) (lf 61030076801067)) (node (node (lf 8338730055520019054755) (lf 3441009) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7010609527555859234970) (lf 16577716375) (lf 7584210991)))) (node (node (node (node (lf 1335443) (lf 62129856913489) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311901) (lf 14564368537)) (node (node (lf 1450129) (lf 139104127525053) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 12080783412) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 1585318752055656528)) (node (node (lf 119307817394327) (lf 3244315) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 119859653066816) (lf 132503030849705) (lf 132503030849705)) (lf 15638143185) (lf 135805189808295)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 16040845519) (lf 1941613))) (node (node (node (lf 581639) (lf 141303419314353) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 14227767301) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472885) (lf 122060556427466)) (node (node (lf 12013756563) (lf 141304224686273) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 16107315312) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 15772459235)) (node (node (lf 32437539397651) (lf 3522857) (lf 32437539397651) (lf 32437539397651)) (node (lf 483379) (lf 128657491050586) (lf 483379) (lf 483379)) (lf 129206375243971) (lf 66527500738601)) (node (node (lf 4362346527) (lf 3408225) (lf 4362346527) (lf 4362346527)) (lf 101716973658265) (lf 12470404363979179180050) (lf 132507057873125))) (node (node (node (lf 1286289) (lf 2040055) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 1187975) (lf 128104447402149) (lf 128104447402149)) (lf 4362592287) (lf 6241820701)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 13134550210374361710628)) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 136355548954736) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448837) (lf 16712016101)) (node (node (lf 3422871587) (lf 3539303) (lf 3422871587) (lf 3422871587)) (lf 11584825526706189451290) (lf 121510330671253) (lf 9298240007368016167116))) (node (node (node (lf 1302673) (lf 141303956054201) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 15301927012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260913) (lf 1135028616763637916)) (node (node (lf 10671562903) (lf 3260687) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 15503777987) (lf 1062975421309026468)) (node (node (lf 10805813403) (lf 3473729) (lf 10805813403) (lf 10805813403)) (lf 4228276247) (lf 5436465223) (lf 131407546245347)) (node (node (lf 55528894275619) (lf 3359091) (lf 55528894275619) (lf 55528894275619)) (lf 846779546229620890) (lf 135254830153878) (lf 7449927759))))) (node (node (node (node (node (lf 548871) (lf 132507192058063) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 3539315) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026781) (lf 5973385241)) (node (node (lf 1695879) (lf 9445854497302006923448) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 16107044871) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568160) (lf 778271)) (node (node (lf 31337759301653) (lf 3277077) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446959) (lf 138550545711156) (lf 62126769446959) (lf 62126769446959)) (lf 13356277897) (lf 13208364209916567371846)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (lf 1396146674166186006) (lf 7449731143) (lf 130307900137643))) (node (node (node (lf 73733) (lf 13577312605488510795824) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 1187973) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 52233044189211)) (node (node (lf 3422724115) (lf 139104060407996) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 14227767313) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 119307817394325) (lf 3424547) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607913) (lf 136352327729216) (lf 132504104607913) (lf 132504104607913)) (lf 1044953874766020744) (lf 9076870068535266164902)) (node (node (lf 12819112095) (lf 3424597) (lf 12819112095) (lf 12819112095)) (lf 66524816023605) (lf 12396716465226540220432) (lf 59930565189709))) (node (node (node (lf 1122313) (lf 9445818464106941382832) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 15301910628) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7084401006900703232156) (lf 1810525)) (node (node (lf 29139004497941) (lf 141303889133760) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 92369177608216) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 15504007331)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170899) (lf 128658162139236) (lf 12148170899) (lf 12148170899)) (lf 129207314768067) (lf 15638257893)) (node (node (lf 106113677910173) (lf 3195235) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184537) (lf 46734814781461) (lf 130307900350669))) (node (node (node (lf 1679493) (lf 8121024568) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 12080021511) (lf 101716705222821) (lf 101716705222821)) (lf 4228341807) (lf 105181121517887267174711324)) (node (node (lf 6641530511650192507012) (lf 3211529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 128108474425509)) (node (node (lf 2214830107) (lf 3359035) (lf 2214830107) (lf 2214830107)) (lf 103916265447573) (lf 14027432139) (lf 16175145129)) (node (node (lf 12013838499) (lf 3457387) (lf 12013838499) (lf 12013838499)) (lf 103916399648939) (lf 990910679573102740) (lf 9298240007367613317292)))) (node (node (node (node (lf 9518817198302440767492) (lf 1080995317913796814) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 1777877)) (node (node (lf 927837191354318982) (lf 208915598770236) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 16912449543) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744829) (lf 14967070879)) (node (node (lf 84628054252200188107210772) (lf 3375385) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 15638143175) (lf 13208364209366475784230)) (node (node (lf 14832607389) (lf 3342663) (lf 14832607389) (lf 14832607389)) (lf 4362543157) (lf 14966989007) (lf 129207851638955))) (node (node (node (lf 1122437) (lf 141303419363565) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 11275378728) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665325) (lf 12765570287955624935450)) (node (node (lf 3422773267) (lf 901182) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 15301640209) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3309861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 126458065109076) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979607107) (lf 66527500755045)) (node (node (lf 14966579355) (lf 3178841) (lf 14966579355) (lf 14966579355)) (lf 35737953443865) (lf 16174948557) (lf 68727060930661))) (node (node (node (lf 6198790635083801870468) (lf 679987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 15704563818) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298010295745849426076) (lf 6241869853)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992677) (lf 116558433779736) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 1876069)) (node (node (lf 102814874558611) (lf 3375413) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 128658296356966) (lf 1482805) (lf 1482805)) (lf 1053962173263995074) (lf 132506789404841)) (node (node (lf 864779649745649808) (lf 3457381) (lf 864779649745649808) (lf 864779649745649808)) (lf 1116994424494424216) (lf 12544200349672429731860) (lf 139104396091621))) (node (node (node (lf 918828892453732484) (lf 141303956300009) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 12885426183) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 139103053766861)) (node (node (lf 7822230220957885309060) (lf 3244301) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 1630403) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3522875) (lf 2214830101) (lf 2214830101)) (lf 846777897163571348) (lf 14027432133) (lf 61030211084387)) (node (node (lf 15235080355) (lf 3285391) (lf 15235080355) (lf 15235080355)) (lf 105015911276699) (lf 16577667223) (lf 7584211047)))) (node (node (node (node (lf 1204359) (lf 1076488969238724782) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977629) (lf 1777817)) (node (node (lf 663569) (lf 141304224653533) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 11274616849) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 6376103969)) (node (node (lf 84122774184073) (lf 3522841) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783085) (lf 136351925076026) (lf 106114751783085) (lf 106114751783085)) (lf 14027366537) (lf 131407143526599)) (node (node (lf 2080595991) (lf 3293515) (lf 2080595991) (lf 2080595991)) (lf 4362543145) (lf 16040714443) (lf 1071986469458493610))) (node (node (node (lf 73735) (lf 141303419363505) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 12483338298) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021021) (lf 122610379350171)) (node (node (lf 12013707411) (lf 7382745150) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 7181459523)) (node (node (lf 7969822190145161576584) (lf 3408169) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959857203) (lf 138552693194836) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 8191210140627843104918) (lf 3178845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288703145) (lf 5704933395) (lf 68726792429645))) (node (node (node (lf 368669) (lf 1859763) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 16644087928) (lf 97318121824421) (lf 97318121824421)) (lf 35738356244527) (lf 68725718605853)) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 15369543875) (lf 59930162274341)) (node (node (lf 120407194820755) (lf 3506485) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 131957099724906) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 136905372803301)) (node (node (lf 2617548835) (lf 3408231) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051498) (lf 121510599237829) (lf 139104396091565))) (node (node (node (lf 253959) (lf 136905775325369) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 14630469639) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105565935485086) (lf 1135028616763703500)) (node (node (lf 10256524826167014998022) (lf 3162383) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 105565196386356) (lf 16040452267) (lf 16040452267)) (lf 1892551) (lf 1062977070778040516)) (node (node (lf 6241361941) (lf 3375425) (lf 6241361941) (lf 6241361941)) (lf 4228325415) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 1351717) (lf 3457393) (lf 1351717) (lf 1351717)) (lf 855787295844221098) (lf 16577519767) (lf 7449960551)))) (node (node (node (node (lf 1597587) (lf 62129856716849) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 136903762026649)) (node (node (lf 1712273) (lf 140754468831452) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 141300197695665) (lf 1585318752055656480)) (node (node (lf 101715094462601) (lf 3277083) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (lf 1044953874766020804) (lf 9076870068535266394310)) (node (node (lf 6375596055) (lf 3342673) (lf 6375596055) (lf 6375596055)) (lf 8120639529) (lf 8781650092566125297862) (lf 62129722712165))) (node (node (node (lf 1122439) (lf 9445818464107210014928) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 14228168788) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 122060556427418)) (node (node (lf 801725406134829203) (lf 141303956250817) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 15369789635)) (node (node (lf 50031738724379) (lf 3162411) (lf 50031738724379) (lf 50031738724379)) (node (lf 417827) (lf 131956025983066) (lf 417827) (lf 417827)) (lf 129207314784459) (lf 66528037642281)) (node (node (lf 2214830105) (lf 3440993) (lf 2214830105) (lf 2214830105)) (lf 136901614280873) (lf 1744981) (lf 139104396091627))) (node (node (node (lf 1417361) (lf 2023655) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 10200743943) (lf 101716705222823) (lf 101716705222823)) (lf 532543) (lf 8389369933)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 98967321215016) (lf 3154468903) (lf 3154468903)) (lf 14295867589) (lf 13134568224772871192612)) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 138554572243056) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315529805) (lf 136904835899561)) (node (node (lf 6644129827) (lf 3178857) (lf 6644129827) (lf 6644129827)) (lf 11584834533905444192282) (lf 120960776315076) (lf 9298240007368016167084))) (node (node (node (lf 1433745) (lf 1153058410315186392) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 15435874311) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356162593) (lf 1135028616360984732)) (node (node (lf 10671546515) (lf 3293455) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 126455917625396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503843527) (lf 1062977070777794724)) (node (node (lf 10537361557) (lf 3522881) (lf 10537361557) (lf 10537361557)) (lf 4228177943) (lf 6376005711) (lf 131407546245323)) (node (node (lf 29140078370853) (lf 3391859) (lf 29140078370853) (lf 29140078370853)) (lf 855786745484361882) (lf 135254427353238) (lf 7449927727))))))
set_option maxRecDepth 524288 in
private def p2473313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eba635c02d0052323262cc343084e0db21bec3b7064e128a085c37d14aa042c480c3a110d1235e03d88d7120126ae20783d8934b215c3c948df82b619121bec37d0c2a237a4a8c9a5142a26f246fc38d10ba22143b4839d14590df630a837c91b3254c1ec88db12d50df61be885d021603c4015802918b228e46698a31066a237c1bf835b12a2236449b8cd491bf21746698a31066a00b4014802718ee333451e895112ae236446f89111356044c63585d498b30df422f8cbe86fb185462c845310ba042c078802d005600a40138cbd147222ec45f8a5914a2331451e865b0baa26944d389ab11b2236c46f8911126e285c4ab8113112222340dc84010f5e29141be888509461cac3af830104aa28b21bec02b00520eec518837d06b5331645f8a5110ba26442ff868109ee337c5244cbd88be316630a80f110ba3162657cce7184131e60ad83fe8217042c65e4c1b8fa201ba60bc43d114524f6470893c8217042c30180f110ba31e451c8c1b19a628c419a8caf06fe335c49b88d912a2305a657c60301e2042c60d8caf1989306e42e88bf0c0e294451e8c1b13222924680c68119bd24e6505893899ff1da44424c7981e2117c63c4cfd99e6224267dc68511693086016802b184133e627186f699ef1f544244cf58faa331a679cb7f12a533c65bf89a699df1fbc676c6a90e0d33ae354870a99d31aa43f7872d0e11339e664893699cb1ffc4574ce389ee1c7a670c68319bf1fbc4564cdd85f2023a66dc74b10fd336666889788b03160445649718ffa22b2212c9710849335e3018cd590ba21fc650c02b004e1cac3b48ca099a70eec4414cd1942a2542667cc870bf9333642e8c17805600a460b8882995f32f4301885d1962300c4438a49078a32ba665c85d1891332650a89ca998f1f5c0374cc58056009c42e888310fe0eec1e2872b146228b419a825107062e5449a491593862452661c61118c5330642e8990997f217443f87630ea2309c5284cbd8c16295265dc76310fd306e3038c1a98ef217463b4cb98fee1c3a65bc4df0bbd32d64ad8a1f12ed32c66018cb099671c144334919941a2462658ca490ed232be1188a2c98f321743038c78995b06d423b4cab916216244574ca980f6051c47c891b941e246a653c72b1901329622988b0994710cc1fc4ca184a228b264fc7f5115d32763b086f899371394037493b8812224246ec8dd1275326634685450c89325e26c85de992b1f6c0374c9389de17fa648c753191f0f144404c8d8cb61752645c7fd19131a1445649099236283c4844c878d0222b2642c673113d320e50a8a12990318444424c7f8c22220a63ec7ff116d31ee4c886110b3217fa63cca3d18ef315c4c84c7587762202639c61510fd31c65ca894e98df0f14636c769186531ae34b88b098d31fbc633c9cb0e12319646c89d698c71da46174c618d0622c262fc6810bf93176627871e98b71a3c3004c598bfa315e34088b098ab0c9c2564c538fd21c82628c721189f1fa44574c4d8a8e1912625c8bb18931da44404c4786b63116470895898870c9c13e4c41887e01ba61fc8df135530f645d8882939f17444d4c9cf13f226a261dc35b187326ac4e18956986f0f146194c35942a2692619c85d186318544424c2f877e2212616cbb712a930ae3588c298fee1c1a613ca49184b1fbc4574c238c9a2242610c6a90db924ce5048932983f0f5c4b3c8e312cd3076015802906b5306e51e8c1989ee301a60bc3bb06b628c260ac74510fd304e3e288a09823186c43f4c0f877622fc4404c0d89ee1c924c6ca091319302e3588850981313a43834c078c1e17fa602c43d0959300e42f84f70c2a17fa600c91f128b27bc4a24bff866e103c1ab4bfd866a0e44118835b17f71c2c5fcc94f17ef287c4ea4bf58aea01ba5f9c6a90db52fc63d987b500b52fbe21c806e97a715ac5e949918c2217f24c1c991141a260a5f6c6fb0df215dc3e9806e97b7166c5ed4beb85421e6a5f4c6ab0f3e1de25f3c807011d2f96400879a97c7216c42c4be18d561e943bb4bdf8d561e945c5877717bb28444f0ca1f13c12f6e17e808e97b31b1c0114bcf8d7e2f3a5ebc56d0c852f564ea8a1f12692f4e2b6889e97a30fa431f4bcf8d82008a5e6c29107f52f2e4b08bc993f2276a5e3c233046a2e1e5c3800e978b03042e74bc381820d6a5e0c18f07f12efe1fc8bbd836a18fa5ddc15b0c7d2ee623883f8976f23744e74bb584620e0a5d9c6030bf12ec646c895106b12ebe3618858972f003c1028b96975b19bc0374bab886e2e4a5d4c3490696008a5d3c7930f360b4c2b6806e974b23e4467c05b119e23b25d1c7eb0e112e86464800e973f1b242a38798973b1e6c5cdc6c90d96008a5ccc00f172f016c4648a0d11d52e5650f895a97271f343e5806e97230d0c21383f8971f11944574b8d8f5e2e2e20c888e971313dc2fc44ed89da15042624b8780f6233450788f8970b233c5c1c8f900f52e064468b7f91b6285a5bec4bf097a1e425bdc73310cd2de639c886696ef03742f14b7581c6178a5b9c39b10d12dc6399886496df2bfc3998b0296d32da45b34b6d965e1ccc5994b6996d20e7c1cd821915c52dae27185de96d30e341b68b67872a0e6c57b4b6596ca2d2c5a9872d16b92d965b28b450e662d225b2c72f0e722d425b1c031016a05fc0ae807d00dd) (q (ReplayFast.packedGroup 6 0x32847198aa507762a7271dc7631bee2af455a87af0fde22346f68e3997ee284271bc7570e8a37a455e4e3580fa297408c80b3020138ce19a838d013a026c4588ca108a62a9425483c508022a64716c8910406388e50e8c4506ad2fae70e8681010201f434886350c6e38b4560885d17d536c650f89f097d736c445f8abd1c4621ec1e2807f14ba22b44588db30fd21fbc2328ab9156a2a84361872117d60902711cabd1162388c229846517222a82718c8150f2138be1a183f89c5b38741328861118638a470d886910ce180c3058a9507862a64715c09f01321cac39e852909c62ac270dc2651c5221a43058e1a9c53026c04c838d072a0e8454e8e27952a184c712c0e30271371e04f80991b8d386e70d8a949c47027404d805f00ba22b44588db30fd21fbc2298ab9156a128c361879b089e38861f38858975f36cc3f78ab9175e2ad270fcc8313793876132808100fa19ac3484e1b84ca183c04f809b013204dc09c85f30bba148270cc7eb0d621c1a70bc33506ad382e0608e0a9c2b03741b94e1381c62a526e8c60b1ba10f361e680e307a1382e26385e29c13375442c4d0384062fca4adcd0312b509966ec868100c2017433c86350c6e099455e8e0b0f7e027c04e8e091a3621123c5c78b07fd309e30c8c269c2318144324e099c121efc03f805f113620c43cb879103e6215c1518e0f994a0fe2704cd1b1c11383610c827e9c172ae445687e90fee2ad43a68e09813e027442388971085381e04f809d11721d2c4234e059172380e3b18e0190ba31ca132cdd900c2017433c863504c937fe68d87909bfb346c3cd42658d0209926fdc79d0db137e627b8ab484cb027404d807f14ba337c55a885f09ee328445688b1154a1fa43f6845308ca2ae455086c3085a2fac394871f094609941204df7813e02646fac4f70ea218542934df38c0a2dc26f8c60703861a7a6f7c0cb06b537b6395875d0ed22ac454c8deb8d52369a6f4ccdf1569319611888510e1231944ff4de79416257a6f2c75d1561276650589d89bc71d4443f4de18c1221a26efc7ef0fda2ad455c86c30f21377622c88b09bb718246e84dd980c2017433f4dd780be289c0f3821c9bab007400f86cc9ba7130c25f852297b3297451386c517b137461d988689b9f10044484dcd84060d7a6e5c30f04a5372626384e90a41371e39585289b8b0c3c4114dc38fd2210a6dfc09f013a36fa6e0cc71070936fe68d88469b7b19ac31e4dbb8802229a6dcc3bf110136de22c88ae9b6b2af46d9c7ed115936c66508aa49b5f152c3224dad88b231826d5c09d01321cac39e827f153136a6366885892ff121c470c8e112fd369e11887089b4b070c0874da396fe36126d0c45f0705367e04e809b00fe01f423c84aa96ff2dfc4e64d9d8e5e21926cdc45308ca12a42168aa09b330e344344d978e7a21926cac24b0909364e22a83849b231e946c7c65b111936361c6886a9b17070c22c84869b1316d42db8b989b0f0d141a380229b0b1e944474d8388be0e126c0c60310d135fe44c83f69afb027c04e879d0f4a212445e8ac49af71aac3cf87390db1233650788cc9af3027c04c875509ee148a6bbc1c3091935d60df810e974b2e9403d4d73866a0e126b8c77b0ef2156c2984d6f8fee319a22ec1bd08ba122a6b6c865158135ae47189d51ac535a61df827e9acf031c1ac4d658fee2ae26b1c7f70e11358620184869abf1a0431f48eb91d6016a6aec453115d354634086831aa1356e4218abc9ab30e9c4344d578196173a6aac60310c92e165c288ec9aa70eb44344d518c7a2ab25d0c8af08a60fda4e7c9cf0db1232e4658ba09a9f10644484d4d81960d625c0c6d9170227326a5c285051218b4315813f028614bc2968b989a9330b436d48b388b222ca225c4bd0ad2139a224c44b00d21122642c8bd1a9231043ea8c849a93228c450867519e9351e35486ab16a620045ac4d4581760402620c4411881350e2b9856f0ded350611f87249a7f202411f87209a7b2f4c2a44d0f89fe343a69dc85f1a73008427e871f0e4a20241204d378aea139a69ac05f00c2027c3f288489a5b34a43ec87db1a5934ce5258a471a631aec37d4d2f9a521f5c3ea8d2d975a01bc695c441114534a644f88a1087e2eb2693c683168134962fe85090c01348e0d281b109512eb63388bac9a4310f41b74d1f89ea1c7a68ec6811a352f9e4048be69a371fa44564cc7831215e46634d19864e129268bc4d70df534561cd88669a2708e413d4d1183c60db2687c8070e3d343602681369a17089c3944d09949a1e945224d07859e01ba682c7e918cf117c4574c278782220a1bcc6c30e3d042e52a8c6706f221740858a290c420e34441437f91321be21bcca5510ba2954633838d1a0a0dfc51c88bf14a20de43a88c2686ff2954633838d1a0a0e5c516876506fe2942682c10b14523356310888498cf295466a885d0216319c5144d03943e272266ac10b1452186407883c719aa28e266bc45f0909335642e85fd199b1a046504cb18c422222650c45f1161319e30c888501e232c4650437f8e561d7c3a98ccd148a29241bf86a90fde319c6104caf97ee2722650c72b0eba1d446578ca0999b1d4c6134caf949232bc5224cc584321d6c37c4cbf8d7a216265ec2190eb6323635e87bd0df116062bf858098ab0edc62a4c778686) (ReplayFast.packedGroup 6 0x11d60d881b5132111ce23a808908e53b0650b89bf0cc222440b8869e9d7f0bdc1524ebd8cea19cc037426f84de09b42944ebb80d601b42234eb98e5e219a75bc37106da062c0744eb5962610245914eb3806a1bea758c3971d5f0cf422a83829d5b27fc4284eab841a1be266ec04319b93a9e01880350bc53a8e3ab86fe9d270b2c2234e7d8c22178272cc2031cb2340a72ec1b10c01396e35486ab169d23de50688f69cb330b41ab4e55897a152a71dc61b1681386e3838caf0db137a601880350bc9376619b83569b5f17344d486dc97972f2c1c14d878f4a22326adc72d0db130165138a5d1b0d2e6e30d8e5c934f282c4d349db87e621624e6c8211cb227ca4afc7ed18cd244e50589cc84cb3014560861504c9236e505891284cb09946f48c051582236c42e85f909d217f43358aa900fe01f44af8aa508ee117c4ed88b9157a37dc72a49db84ca37a46028ac110ba236c3358aa90bfa17e4274895f154a117c441887f1bee1cac1c684e901e201f452e8ab5173604041e083c9153a2a6419a8231070a25844fc89db0e1a39bc72d4b9b956a1cac27480f10102018405d80b91d462a843ae8763067a2ac455e8385179633ba4afc07d14ba020403088bb1c82220c43f8a9d078e0f143958a950202351454c80cb1d32216435386bd0d862ac455a820317f9236e46d8c051582017403086110cfd236e5628c0515822174132805f00ba191c2fe80f11bb2386c54e88db1736113c5508baf142e282c4af8335013a026c03f807d08ca11e474d8385154a0e342514b9b8c8e37a46028ac104ca21742fe80f10bf2027404d8a2714ba2ea426084bb0c8a178c1f483ef1c6a128c5528a1388be3a6a46dc6471bd230145608ac504ca21742fe8dd91c3617e404f809d00fe01f402f805d144e29740408061142603ec42c8daf17b22e6c0ae8e5d15621f9440b8e3b11b6356a727c8bf19b536be6d7885894272a7419a885d0bfa03c403f807d00be289c52e808100c22a540808393017239f41c2895d142a284c5d7888d112222bc550879d08021fa44718e931c9d39f604080611d4d386e6f48dd9180a2b04132885d0bfa01f452e8e1b152a04046a2885d0bfa02e404080611cfa3a9e22984651d462a8273ec85d0bfa02e407885f9158a39f47538ea9917e334a753c07f00fa02040308aa508ee070c1cc8ea31542102419e8ea5890e32d41c24ea391c60ffc42c8ea18f1e191273ec85d115e2af43f78e95156a13f473e4e9b866a353c1c78e9a9b5f2e6c2618dae9d3b220c442876311893a263d78cef1d0f38e44464c05980a3a1a730c60f1cc13a1e74e8e8904ca3a1c4344e9f8d621fdc6d34e9d80ba0184714867e9d132ad402e80610cfe38a474488669d37285c6f383849bf303741b74c059bd219ac55486051bf22af404e809b10d20e341cd8395154a2a7445e8c0492cb26044b24e4f90b21e443c9854703e2393a74cc01f017236ba744c72f1562183c72b4e878c0639826fccdf90c1e2aa4744885f1d0d3a4e322878f07f93a266ec8e891d263a544574e978f1e0ffa74ac7ef0fda2ad43618ab89d27215c6f4807f00be289c52e845308ca117c5508aa5085a0fe41fb815b03e62e6c1524e899d12216413286011bf201f452e86171a893a4610c82749d1f11941c24e8989ee3a22746c07d00ba3a2e05e815c9d132aa4743cdf315693a163e28e1c903f207c2454e8390be007c27e81010c013a063d7888c9cff1fa43c94e7d944e29746c388589cf70f0c2514e59942a39626fccdf91cf3219c7148e759c222aa2731c0b907f138de3f58ab89bd338dc55682651cc637a455e4e6b973621626f4c6831cc237a2731ce3704ca398473a8e63155a22f47354e75956a398c73a8aac9cef0d3442c4e758d0622b4739c09f013a1fa43fb88450f7e2ae2738c9f712f9336e42d8cda9cdf027c04e87e9108a381c3df8d659aca2ad2736c8b11b37027404d8d9a9bc7216c6f14e6b954a39a63418ca09bbf1fa46ef4e678ea22212732c09f013a1e743d2884310022ae2731c05d00c219f2730c85f1711397e1a18cbe9cbb1d747284e5b8fde2af272cca131119395e3958e509cab309455a4df9813e026439587331bf2149a6e4c09f013a3722729c683115927de4fc89f69ca3138c04f80990a51393e5d482a29c9b1d1c37b4e4b868e2162724c75919f1391e3e7809f013a22e43ab88489c8b1aec10c87490df5390e3cf8e3e9c83027404d83bb180938fe35586da91f723ec03d4e3d8e861bda71bc05d00c2183c33c4e338ec22a626e4c7cf1089270e23288b09383270c4e04bcf8f42223246dc2650c8e020403088db11c7007c0ad8dae91b71a9c52e8a2717b22ad446d8bcf1561236e55c87eb0f42027c04c872d111a284450b88e311b627544e687070c22372436c4bdd97ba1de2712c0f1070938762a38b9f07e6191270dc09b01320f0430f8e249b7f0f9c3cc4beb952a038c1dc8138975f103c448426584ca2fac5d78dbf158231fe42e8c7e9b7f386c5d7cbeb1c3a2b1413286810c8e0e347198ac10c1e36fc55e8b7915622ebc42f8de89b7f36fc3958866975f027c04e809b14ba289c45688b119421fa42298465154a2a842548401084e224454e8a17066a236c4a9886706b21cac06088470bc62af426e8ba9175d38ce42e861110fe38cc71b8ab09c67))) (q (q (ReplayFast.packedGroup 6 0x23b67a687f900f623e450788ed1e961eb43d5805a9ddf3d6c59988bf166a0c9c3f484a10e5629d45548a3f1dde2cc43fb8b2f1ed23c344218f591e2a08f47a783f710ae21547ae4f5984fa01343ca885710aa1c82786c3270b5a128c786885707f21e540d1804d011e08f413e4f0d9e1a08f4391850d04f93c367ae808f10aa3d62777cf5b166622fc59a83270fd212843958a75155228fc7778b2f1e1a3d547b08f69871a0f0c7b3cacf1ecb182c4344f618d86128c0e5817d0f2a0fec42a829f1eb93c363618843134a16bc2d68299053e01bc0478f5d02963c32777cf5b166622fc59a832709421cac3978eef16593d6e3f484a10e5629d45548a3f1eb60c6c190849b0fde1fb45978b310d863d8459a8739165a3d8c3e3806f1eba21541fc83f7029e0a843c380231e7a135c2624f638d86269437c82a104ae3cf43914f618e5629d45548a3f10b63d76390871f1e2a3cf627a84f11e793d6e250881b0e562aa451f8f5b0802109c216842b093a10a457c8b3700de0cd43f68b31111e285c50589531eba1ce47678357165a07dc3e38f5f89c21bfa7aec7ef165e2cd442d84a10e560de27adc7e90fde1fb45978b310d862064250872b14ea2aa451f8f5b166a230439c8b2d0f8a229c4d287910dee15ac14c84d700de2ea40c183f89eb712843958a75155228fc1e2885b09461c8438f823d09ea13c40478ba91eb3068c1fc4f57835e0fe2663c8a1198e228a7aac7c10f8601ba7a9cb9311412fc614c83f6970b1fcc3fa8bf11e8e2e147a548f791ee01ea5f8cf471e9a2fc27a8c5390f213d3e16382a49e9b198421088909e97223c4468421083e197c02d4f4985d20b9c1c14f4788da3d1634388b097e32e145f84f43818e10841ac4f4182ee0d6279ec08f17523cf41fc48f380b626e44794f3f90961b6279ec15500453cee3d0888e9e7319345954f37908215cc4234f359dd62be2799c85d0c32220a76aced510413cc63418db29e5f1e54251827d069227c412382f307f53cb63418b2a9e271b0c3638f12919b23340074ee99dd212a2795c38d10cd3ca634086009ddf1fa453a8aa9147e1fdc59886bd0f7a1e4c14c8843053e16bc2d6806f011e052c77783f8934b26941fb49879412261a1bcc7e90fde1fb45978b3109ee0de2250c4a1071a0f144338b349e4f0a7c1fb4f2581820d624c2ca0f13093c8e77484a69e4310b44504f1f8ed232c278ec0b502fe03b278dc1e504453c66026812e9e2f01bc3e38ed29e2b07b40f583f69e270a941fb4f118c9a2232787c7ef165d3c3642a83f89e172ea4278871e9e0f0b0c1fb4f03894a12ac21581a903993b9e3f487ed1e0d12862508b2f09ee1d5442f8f03064e2ccc77386010d02321c6d987e91e0f0de45984ee79e060c6c2508b2f10be1d5427b8f07166a3b9c53a8aa90c2e013407e8527011e163c2fc4f098eaa13dc251879510be215c3928d0f0c0208f40d4808e9e072aa453a84a1165e3bd45678f031e0f217c3aa8c309deb217c3aa84f70c2e013413e8527047a17fc2fc80fd0b1e023a250cef509413c1611986b50e113c0e7318b349dd327c41fc44a1894231b47744f018d063bf63fb88ac9dd33b9c59a4edf9ca62caa766c2a107ed1e561fc89f1094512865968795147e185c0268137039212847748b371dbe3b3459a4edf90ba3b7a250c617009a04dc3808a750942127477d8b351dfa1d9c13e827f03c6091c1798867072a2be477fc34307ed3bf651f8617009a04d409b8185093a3bec59a81c914ea2aa459988c116f20e5457c8343172203541fb815f18b207941618bad004601bc45384ef09a615cc2904efb90ba33fa3cacef50f293be60fb83569deb1d846198b351dd62be477a8acf1def0e4c4334ef59dd62be43b086171de22cd4779c39510cd3bc642e88849ddf2ea4776c4d70ded3bae10c8c588f2b31b459a8ee70f2a2cb46368b35147e03f40268ee9166e3b367668b33064e1d9c252827f04fa109c21481e304453ba6026861714ea2aa451f842d094a129c18d83210396023c03784f30b5214842698d370aee2292766c7af1d991e566368b350f2a3b9e5678e638742219a6b5c34b1cc5272e34085f88f2b2cb4354870114ea28fc30b804d01f6272c59983270ece09fc13e81f7044e078c011824709de0bcc17d85250a4e131c22584bf10761b743ca89c91ad62cc24e5c0fb01fa2cb46368b35155228fc4e588551dce2cdc21683f707f23b343ce879f114e2cc40c18299175a057a766c7ef115e22b45bc886506ee1a6476649cb8c2e29d451f8d0113962ea4735c4ef0bf1272e59680fb0c2e29d45548a3f1cd6272a773c819111623024e5c7ef0d5203f402680fb115a1a042fc84e909e613bc677808f004608e44e549d589d227524f8c1a302fa07324eac5a10a41272e4eb89d5142a287c4e589f10db6208c0fb830104e93b963b288809dc71d7c4404ecd9d9a3b864108db19b62275276fc769110d3b762a184c49db71f7c4244ed9829e0fe276bc8231dab223c64189f29da7138437b4ed187fe0fdc0c08ba69d9f0e341ca8af9084e128a60dc07b11ee23923efc7d318351f763ee806d0fbd3b3635487ef0e1139ae53a8a3f0f3e39ac5984dc58e763712765c33d08ca0f62764c06b00d21f82763c66b11463b1631f863d05a606045e9806e9d871aec4c8c4f50e49) (ReplayFast.packedGroup 6 0x16a4290449f8d1a18f2247c25f14ea2aa42378471011e123c24f8b9d064e2f9c3a785ad108d23e6599825f14ea2aa42378471011e23e46ae4c0b842a01ba47cc7e90fda23e24ffca1513fe302a76dc7bf11413b3e2168cc709593b0e0e584ac91f32cc42298a75147e22c434188f8892721042c88848891f097c5ce849f0e9e2aa453a847117ce123c249846f011e347c12f874f155229d42388be7147e215c36186c70d8a008c12f8a75155211bc238808f08a616b44218f4f07fa056c6308b2a973b2ccc12f849f14ea2aa42378471011e114c5ce4c918a8a1b0c405879097531b0c3944b9d89ea1d5477388ae893f097c5978a75155211bc238808f08a6206c24f48f99656151464c83f102b62e7240dc5ad115e22c43f487f70d021a0c59884f3165612862a2859e893f2cbc12f8b330fde357212fc81b10be097c24f8429155228fc215806f103612843958ba9165a13dc27086bb0e4a098412b88f89753127c1938b331d9e206c250873919222cd24f3c9f913cd127e767881b1df22cd47b4849e91f31bfc2b98522893f206c42f8ecf0956206c12f842b14ea2aa427b8ef5039a3c0c133c1a50c01097e51f8aa914ea1284395849f10363b3c7748ee31df22cd41938b330e722cb435d826704be0c8418d8ec310aa2ea447c83f90fb2228c69681830cf13b0e7618edb1826204a771c49f10363b3c2548f0d1dc62cca786ca7515522f9c69181a91e13217c777c4f70c013b8e7678aa909421cac40d8ef9166a127c53a8a3f0e723b8a774c49f10363b3c25384a5063612843958ef9166a0c9c5998739165a0c84774885f1db53ba65548a3f1142228c69687d9031219e276dca75155228fc7744ecf90363b6c24b849d09363bbc59a8ecf166a29d45548ef51ecd3b6e7778b351db63da45548a751036127c5f38327094607240d28f089dd33ba447cc6bb175223e43e487810f8e202c78983fa9e1711ac45748f98d762ea447c8d309dd31aec10682571e7a1c9276dceef166a12845998739165a206c35d872b14ea2aa451f88c117521f143ec87db112e2cc40378db30d021a0c59581530c7d25660268138903712843958aa9147e2cbc40d8959085610a40378f0b166a2db439783270b5e3b6c596495990362cbc24f84a10e5629d45548a3f12b22cd45b6872f064e3b8e59684a507863ba442b84a5078612a44f88ee907f60d2417b8ba90f023d3a4acc3c5094a0c9c771481b965e127c40d84a10e562aa451f8eef166a2db439788bd105e2cb459b8f0d1e461004213842b08522be4037833509c21bfc0fb835712b2260450e889110d21a4c4564f23965e12847778b350e5e2cb424f8b6d105e1cac53a8aa9147e3c8c4298ba89e4712847778b3516da2cbc3978b2d093e20bc3958a75155228fc5d488570d821af435f83f700460bdc6b588170b3a166c3004ba98dee1be45d484e1042e01ba687c7810df11e5642f8d0e893f127c250872b0f2a0c9c5998f231df22cd439c8b2d1e971aec67147958f2a10b459b842715f20cd42148aa9147e10ac0378401093e12843958f3716663c8c77c8b350e720e5459686bb09c21bdc698879d1ec13cd63e386fe99c7217c6714f23893e12845b68b351e170f146654795893e12843958a75155228fc3ca832706360c845998ee31e160fe41fb8ef9166a1ce459686bb1e960a9411d820d0e4634c427a84e11e27023c0a5806e9dc72ccc2508aa9165e2db43968b35165a0f147718f1f10aa3c8a47cc4e10fc5127e7898b3511f20c9c59984a10e722cb424f86bb147e29d4395849b1552217c7ae4f13947e29d4250872b093e3c2c47c849b06420c6c554885b1e263d7224fc8f9064e127c250872b16da30cc59a4ed98f0e190a5d4c6f70df2135c1068ba91db2008a786c38d072a3cd247cceef166a12843958aa9147e1e54216842b093a10a4767806f1e1a23e44604f61911e07dc7114f5986ae254e505895291f32cd42d788430aee21a430188f89e1b1cac5548a3f165e2db439785af165a1f7c42147959dde2cd43ca8f6109421cac53a8aa9147e3da478583f707f2128c7ac8f0d02fa08f411d88431eaa3d3a7b0c795094228fc53a872b1e163d827aec721047a3d727b0ceef166a12845998739165a3d6e35d8f2f90be216278bc2170df11e567778b351ed21284597872f165a3bac57c839509462db43958a75155228fc7ad88430b5e3c5c797821710ae01bc0e587949eb72aa451f87df03963d9a4f1ca1513c53cbe25188431e2e085c03781cb1e5e145c37b4f1784fe145c37f4eef878a12843958c32903712843958a75155228fc3f48eef10360c9c1908b331eb62cd45b68739165a1aec3f68b311e9610ac78b4f4b8d763c2c76882a106420c6c79e83f91ec61c8c3e3825f00de05f42534ef990b6324240dc4a11dde1fa43958f4b08562aa451f842900de3cdc599881b084e2be42168b37066a10047ad8b35072a1ce459684e10fda223c5988a170f8e282c37f89531df13d6e1e287ef165e216c6244f4b947e29d4250872b0fd23bbc25283c5166a0f0c7a58f0b15523ba2785c85710aa3c2a7a5c7e90e562cbc5b687f70e5e210459887bd16593bbe250872b155228fc7ad8b33064e22fc59a8eef085612742148ecf00de2cd43f48aa9147e16bc4218f550aee2cc443487f70c062cbc47cc4f70a3d)) (q (ReplayFast.packedGroup 6 0x1fdc5a84ff9875621a27fbcb311b662cca7fac4651f6d3fce35e87c5113e228437b8575031e19e27f8cde71f6d3fbe3ab86f89fdb051c068890512393fae7f587ef16ae2c9455e8a531fa53fae5258ab516423f4c5a74fe98d761d1442d871e9fcf03842f34fe59f7221a27f1c6bb0ded3f8635d8cf89fbf11a42338ba49fbb295c5608fd316b13f6e4568db30fee2c0c3a58afe9fb336cc5774fc98c3e3f227ebc90511dd3f5604b80930d453f4e7e386750ce63f465c98c4111413f3e556801b002e00644d84fcd861e29727e5c33713413f261e388829f8f227c451844117253f1648588fa9f870cdc61a8cd113420d6c6ec86ad0d5e0334062840b119623ac7e0c6591f7f133c2e64fbd924607127ddcfbb07620e9c56f4fbb95c60eac57b4fb9873e0e5456f4a7d880629f27dbc33d07053ed614987969f6719345a04fb18b1e16642934faf9f12130c2ff4fad88aa10242424fab95c61cec5924fa985423b422d2c5a50b462e92289c5130a32210a7d3c0e508760dba7d2c3a1073e2b1a7d1c4bd0c853e86040807d0d213e7e3ef806f09ca1bf27cec2f705f607d27cdc23f0e513e664e18b169f2f0a847aa87929f2b3d543c84f9389aa17927c8c08d0b2a3e3e3cd8a6905453e363a6871e9f1716642ca84c49f13011402085fe9ac71ac46b14f8793863dfa7c2c7eb0eed3e0e0d7815c9f03396c3d286d89eff32845844f7d8d561b627b1cf6316ae1e945a44eb380663aca7bdc03300620dc27bcc6cb1eef0d1442c4f75906220e43c84f738d9221627b8c6c50e3d3dbe39d873f16953db61a2885903d20db27b5c36f06ea0d1410f4f69867a1aac11481fb05120e1c0f089609ecf0e5c1cc8ac69ec71e843d78b469ec3182c5694f5d8d921b2c0114f3d8bc606342ef4f2386560b34789c2c10f2534e625e84d91a712a2600e834715113ba620787af151a3b3e679888e9d5b01ac0ae4e59806600c41ba4d3b808a010c3944d398f2229a43f34a6183ca2982677c73f10cd2a4635e87930df207c45304a8d84062ffa544c0dd150b0dc41b782cf043d2a0630d8e6694fb0cdc1d1820306ad29e622a8397090929d62a384c494e3186c536c75d110929a63c882c70f3529960e183af09192986161821c94bb0cf422a839704620e0c65a848494b708045f94a27917a3b3a511c7311cb1287e3628d3a942b1b1469c4a0f8e5a33ba011ca530045282651f8a08940f28ec5034a0594b62812501ca57140528065278a0093fb28cc4fe49f9945627e24f7ca4b13dd271e52389c6937328bc4dc49b3946e26ca4d8ca431361023e513808e92eb289c4ba403f805e00fa506c0331e25282e1758ee8809f00bc027404981220122025c0910095012601b8048809700dc025408f9446023a00dc01b011d006600c808e802f005c04740239512008a504ca750045281e5388022940b2a440114a03951a008a500ca85004527f6534802293f3298401149ef9502008a4e3ca7d004526e65328022936729b401149b194f2008a4baca5d0045021604280228107020c0114045808a008a021c043004500fe01f8022810f021c01140418082008a02dc97500b5003e4ba800e80f726e403d49979372265a478c9ef11e123564f788d491a727bc46945bd941216f2468ca0911a124b6504892c92172824485490594122412474ca0911d11ae650786b89327283c4c94941941e250249fca0d127d24c650689309243282c49048f5941623d24d0ca151d5905ee50a817a930328544d94969942a25a247fca1f11fd25be50f89b0925326044b749179302245a0f0c9f903c121465038850924f281442849219402214247fc9fd10a123f650188508d73271c35c45bd934216f20f0c92903c123d649381e082f724840bd407b91fe01ea478c8fd00f5016e47a805a91df23bc02d48d591e2016a007c8d5001d234e469800e91a323440074e898e5a3a2270dc6a91c3534ee00d8d3a9a73006c69c4bc780762f1a663c09b198d382605e8e089d07006c7414d2f917a34ba35ac02b0d6934d604e8d3499731ac465c4f1f87923c7a647c75f191d328e1a18ca29a071cc46814d3f8d8e34fa6a0c6c71a813c761ca886881ef00e407b4313812a0c4a5f2c6c317c90c4604a8310838b024c0e240d180520342103c02b040d08de01d823689d700f427544d1805a1342024c0270091169e04b85a68097009c02540cf8052033a78dc75d18653c4e1618f1a88eb217423a4f0d91763c82781c3bb18b13ba604e8ee89dd70edc7754e419176390269bc0351a6d35160208d449833217c60c45b1813e16c2073c03101cd03ae01880ea81d300c407440ed806203b2195c09d06550ca604e8328865f02741974331813a0cc20e8c09b03a1013e01f804e83a7026c0e941cd813607325edc04517b504060208100848b010c122424180860902077c03101dd0cb604e832c844b00cc11241cf8136073a121c0430485091e021824689cf00d427342238066088a10fc033043d08860198220843b00cc10e49f1813627c277ac0311e3939562b48e54889700d422548c98ebe221235ac6a90d661ad40078207119228344954ee985820cb247cc1c3074a121a40dc18f0cfe123e036845084bf123c12f885f165d097e12f88f914ea2aa42378471011e114c40d4ee78fda22ba771c5450c792f9e2a28798973b) (ReplayFast.packedGroup 6 0x100421f826506b22eb4065908794563cce1e38f32a10b1d7437f50838c42378a840c6150a5141d64118821060a1692839c79d0ce228ec5d68b9319ea1f6c5918b25163e1aac101873b0db51ade2da86b7124138ae42e8e2b153228bc83a86811d8a2eb4338866f066e0f4c5c787e9115641cc571840320f62b1c83fc0cb11f241f666c8358a0f7217430c85fd0bf203f407d815d0c8a164c260854b1f1241e65c990778d960a5c3c95075915a409c839ca2f153234bc57787ed1fa22bb27a5c337081a3b1e06683589b83290c6e08ec71e9541c60d484a8a0df006c00b80429e972cdc5798b6107563d2a836c35902d20f62804c6fb0dee078c804506b9236250414683dd20d302940a3505d8d761ef482e50678d7a1f2437e506589c61792830c6bb20bb1d0c37c4f4b90ce21a4395873d0e6e180c3058b4d16aa3d2c56e50439cc22d52763cec720862cd22b1c2030d52340c3ff8562a0872b947eec3ab20853f6619b845908064182763c66b1bd23f6476383ab07462b045938fdd1d8a34bc34090629d8f3f6433588a3113e0b4c6f483d320ba1a04763863f0c7a01840408ac116c640642f28ab10f8a395282ecfd90cd6227c6f483d31162116482e90652032419c69687c50f9e36d455c50678cd637a45588fd31a5e2d1c6d98b48a0cb19ac6f48ac11fba34bc831cdb316b9417633588a3113e0b4c5938447031636042f0505b84061b82829c44118822f4c2bb864320a617927ecc66b1bd22a647628681116211645718fd31a5e3f645764e6d92a60d6443480c10c0617826e0ca431cda2cdc57989c30d021a1c342885d0c22407c66080f11b822d343ab874516be40f45aa4dc18e560e4452c8ac3151e0cdc1018dc116523f2456e8465171e0e144ae8cd11c160d6c35686af0d52030c4668b5517061d2c3fa8b5e9b830cdc6e0505996be1fbc5aa4e6d866e188c7368aa9147e2b945538a7320b21a0434386851d8a19bc5d6905f20b62cb469687db16361164201905d115e25ec4bc895312d20d641ec83d7014a05a4654c2e3195141861ac83d9090a23e424380a502ce0c0c068890511f5417e42e838d0752220c30c8acea0b72aa451f90590d023b14338866f20b625ec82e8b9319ea2cc48158b32a0bb28fc55488a10802310458d8459090a0c3c7018b329d8b228c762889ea0b7080c51f8aa91226254c6ec8a7d08022c6c45088a31a5e1e743388b3317261cec71f8b309fdb02947f65059947e2aa46ee8b1b1a5e2ccc6d98b311fa33f1c33786711fa139b61e9866b1146227c169905500c239f47368b631abd415e2ca8e54a0ab19ac451889f05a637a47639051031601bc5e9864320a702d47c150518cd639f2736c2d31bd2184473e85df031615dc2238e6d00dd290e521901d15f5413e400871ea0571fb45c74fc384063f0a521ca43204a40ac1d589c30d064124595504d8cba19644675001866e4002825c3ab20931814434504786b6411642585c70db9410e433872b0e7a1cdc39f8b2d165e2ccc42f86bb09ee338c3e788090e4a1be481bc1e3048140ae4e1868316562d048159036a083217430c887f0e8a1d5c59d8b3f207b1fbc5c7502b90ba1a0c3408337207a2b4430c88830bfa0e341e3902aa07f31c453e503d840621741d480cb06b625545e486151bc6380c2fc8b3b167e13a45074c2d985a0d6a81dcc390ba940e61d48c3b819630ec6ab5037967240d642e86151ff540ce2da85b7119540c658f8745164138ae1c686151105355e3038d569b931a040788cc0948737245218afd14662a745838afb0d0638ac5808fd3205f377457b4e2b95be38ac582902d8e7a40a67dc88669fb716ec4684e2b8d063f6c80f4a439b9238ac8148a43155a2d345588a4716722d1c3418fd31bba2c7a556c3ab2031158e36e8b830ac6233a521ca43203a2ce2521c9c3066e1a043418a43155a2d0c5a08b3d0c2221744418cc11fa60e34815c0f1163a370622c8dc114f940a67158af3153228bc5738aed0d063f4c813cddd15c538ae7159025a03a2b9a715cdc91c56408e5a1901d8d06270a715c3371c564074340868316722d0435582030c22217480f85f911061cac274838d1c16275c61490219cc22cea80fc61110ba21fa80ece2b1bba36cc45687f70c1e40746f18e0316a140763078ea715822c9c6428b5ca0372acc53f8ba4a0331cf44334e2b8c1e405c395873d0e6e38ac5a28e611832401c0d986c50d8e1a444e38fb101f6013a80bc3ab10cd40561018e0b9992334436e8e0b06b537266e486810d06290c5568b431a7a2cf47308b3b20271fdc5c750118b722682807c22f04562e1a802c6130bbd37266e48feb16aa22b43f787f716be2d6c801c6bd0f7a39227f5c747201d3d2e2718c1909ee178c08b85249b933d2c8028701116222b47f584590fd21fdc3e78dc9107e2104808832520263acc80150138d7a293c6425011947634f45914f4b9bba3d2a807c6bb115a1fa4671500d8d76401e7308c1919c616740d986909e97401445687e91e96401a805c6fb0dee4026168821ca00f292c55a8b21190a3faa801cebd1a86400a802c7470eb23faa801cc41115140062058fff83fe0d5a532c30f14c934f63e28d3d1d7a227a7fec85d1ff71d7443f4d3d8fb61af445082cf058a1bf43c9879909ba165c69e4feb916222b422c8feb1b66)))) (q (q (q (ReplayFast.packedGroup 6 0x2afc5c1891b0722430e19b8f4b06b203140a34e6f8cb62ebc50b8953134e0cdc2078c6b1cde0eac5458abf1706246c8298147019a0d742e790bf83f242c2829c5b7018a173a737c65b175e285c4d38c6b143627044a98337081e41246ec8f4b20020d645458abf03f203147374f499526297c737c4c914871a1473744c991ee13245c142e787a6290c1738a33153a2c1c7a48af90cd63b14340902f0cd6227c45190531d893d267a48b0508ca42fa860c85b0e5142fe4578e030c2a378c85ecb030fde2bfa85dcb010fda2c0a85cc7e9171d42de45188a10fb62eb2818c6bb0df13d265838adf0c0a3d2481850b58e9a338a857c0a3070940c654e8a3315fa34b47dd88689e931cf470844c991d613244664dc18d5e1ab446642e7948637041738af320622b7484f8b6101960ea452c8ac3151e0cdc7a48359129e255c4b38c3f215e07e40ff89c30d0e1a148598b8308ce0f5c17188aea16741346ab90b18b6a16dc46650af81960cdc1d48623213e2d847a4835912ae24544a789670c0e2b0c547846507b20f5c45888af03360b8c340868510ba2e0c48d90ab021e03c4856c6150bf942ae0cd81bf0d2e051c2db90389e933d242328203169a429470050a9898e1bea853c6bd0df142963ab874521472d7c6128b549e930ea4065833706b6255c61f894f172a102c206860714b22b0c5478465116222bc3438685070a0e0c7a480f30452428647b8b8311f62344475904d0991427e3038d52a13307ac151503195e60e44579833720922d848188b2908b2100c84a8a7d169a217430c887f0eae1d145af8fcd16a94256668909390ba18647fd5031a0923ccc5b04ffb92ba0e144588e2b81e2317a173cdc105ce290a6bac04904a1293e201907e91a718847fd42e7949e0b9c4698fb915e1234e1c882e6914b185c27b85fe85cf293c8188e2b20920b9a2b1c091012a0952173c46505cd0a0e14183dc85cf426484983370c460b9c3018607116222bc34086870d0a171c2fc84e909ee2d4c84487310d521034205856317f9171e5608a5710be34bc5a987ef16b9158e55f8a8b14aa17e484f84f712ba2d4c66487310ac50b9e84988b1115e1a0434286871582295c19b88a50b8e253c4b382e70556102c5d6909485cf42642e38955176e255c61f8915129e259c5ca8abf1516295419b862311a61e746818b5310be13dc84f85f90c02173c30b80f1109616d42db8adb1aea0b9a469cac114ae34a2173d07305c60b9c0f088d2a13f2afc54580c501963f122e3cabf15160cdc1ad80c50196171c4ae8fc49f870b74173824e8b8f426455f8a8b1582295c52a8cc90b8e3f0a452cabf1516295419b86470cba196431f813b114a253c4b383d907be102c1718ba4914b191c55f8a8b14aa40046ec904d08022e0c45287fb0fea2d643df8b5ca127080c824909891a7234c468891f11f6051c849509994ae2b046968b4a8b8f212c2e386df0f3a34a2849c2e307bd42462ea9033099e23aa839c8f7170623ac82684cf0ba940c65279073206113262da84c90b9941ce3118a4f20e61a1c3428459115e0cdc201907f2092422619b8a8b157e42244a78b9512ce0e14845cfc501560f62844c3371e960d640628a8b157e3f14844895c9f8b0e147a48fc501ed42264b483d919520f5a83dc6170bf941ce4588459206341245934e6f8b021a72715d04915e1293e71583911c560f4c5c79031149e270c34086870d0a22ac839907b04ca39bc55e885d1d2a18fc7468858a0f70cdc1e9907b114610046ec894f12ce425283dd0930f3a191c83d8f331456032c81c835b109625545db86db0e76380c529507b8c8e424c3ce908b1a5e41ec065903906b6212c4aa8bb71a061b6c39d909716a141ee5d6866f0fd242643f6866f175a2e4c83d8ad6a0e70cdc450889f2112100421f864704ca253c5d68b9512ce00945108a2507b20f5c17188f111f624341c28383015603dc11488d10b6a40e2527ce2b171e40c419b83d32122270c34088ab213e41cc4b5897b149e228c200909587b204ec31f4a4f949e1e743f4833707a619bc3389095080623e42428a23061e428c52990a11759428e67a8a2b1496186466d509f87a642443f488a1113e100475d86711bb2111c66882cb058a25e484f87e921422c943f687ef16462c843618792a14323e4242830f2131427e3b18840a12f18546f15095947633d45c9908ca0e7244c4a98dd90802100c83988a2a06307dc10190312126228444f843f04ca2eb401a8a470dfe3a8c3a28a530fde292a818c20307a6270c34090910d0e293c818509180ba017c13284471145293e52790910fb62eb47625091949e3b143388cf5212140c610181f70fd20f4c450889f1d7619c422382cb212a2c7c81890970df22c9435d909d8fde2c8284ac8a10596227c3388265080222ac34082030fd20f4c84e8cd112f223e42429095061e425c84c509d91420b2c44f867104ca10040ff81f904061fa419b862307a63d2c1ac80c50196425484b9099061e1fb43fa848512f225a41ec83d72137051c600828ca133019483d8ad8a12f1d5c420509580ca41ec5695031963e40c43ab87ef1649424e5279093156239bc3e28abd0fda2ae2527ca470f8a1f3c52787ed14a5424e8458d2d1a5e42465c9908f96921fb45a3508d96461fb4592508b8ce234aa844c8a1113e) (ReplayFast.packedGroup 6 0x427c5b08a55151618fc09d8a91115e07fc59388bd16ba1fd45c1904d0816236480042838d260a0c7fccff916690a0e349862305063f767fc8abe8b8f217c45242838d0a1a1c1418b6114aa2a2c2328391171e4224201840b164e413445e8b830fea2d72141c6931ff1002e00389c300162bc48628ae48017171c00590df1669002e1d486850d0e0cdc30380cb2072427c5b08a55151611945c781ff164e22f45ae87f500160a0c5c145c78b8e2cdc7ee8b348b8f171c8258abe8b8f1a1434386810c460cdc8258b6114aa2a2c2328391171e4224201840d08162c9c45e85c716ba1fbc3fa8b5311ee169449181c5217e180c5c450bf8d4a26fc4d38de720a63f12855c03900760e2a6b3c7c50df9293e19b840d1acd07fe19b8a4e80171a041d48607019640e484f8a5514ae2b04545896b0d0e1a145c181ff0fd20cdc3f787ed16a62d64361800b02ca10345c986b9a1c20f5a005cb5316b21b0c54583a90c0e032c81c8b83123626fc4b58a550c460cdc2d286a500160d6c855895707be30fc14090730f261f145a5400b9282246c19b820303f20a3485890b307be268c0a388ff00161ae281cc09701260244352811311b626fa141c9a712a6355c85f835a83ff0cdc155840b03fe2eb481c863f216204ec14150e185021e4a548c8ab171d27ae208888f05660f5a173c46908ce2e0a003c00705ce2a4457c90eb13d6270c323868121c127ae5488af913d6285c6f390f3138543d63dc8a5aa1e71a0442e86111982220c078838d1d1f0cf474750f188b243724f5c9eb138543ae00390eb05cd43be458846708d22244446869d148610442af8ba4a1db18745b550eb960a2a4457c89c315be1a047dc8e6115fe43a639b886695232b7c548839d15222b7c874839715ee2b247998b04a1d33ee4548d049160a11945488c8310ba0cf430a8ffaa1bb1024820c1c3090d409642e8619067a3fea548c465152222c2806ca9d002e006c00c89fc95234124582865b13d722442098411111a1194457885d0d0a1a1c3ce8a9b14ce28c43f489eb1706233c3db87b30f562bf45818b010eae1af4548885893d71fa43ff87fb0fea2bfc5808b030d861d2c6714007800e40941c889ea9e73196c79c49eb800e27ac8124f4989c634c24f5c00705ce3d24232906d18c2290453b8aab1f7a2d048068c45143a27ac458500d98c22aac53b8a4120da2a3459c900d21ba2b42806cc6120813ef680c886716721cac39b900d167505be7ea8a430d3e23dc0b78fbc8aab3d0c061855521cf180c86845558d06290c34e8b83119e23342aa85b90c55438e0c481389e930cdc207846518c2290453b8aab1656196c5d78a1112ce0f5c45788b119560b8c3438f489a4f412469388b098ff2cbc3f78b32832f065c0558146910f1aa439886dc800f221c31182e708ca001c5728c7f21c5439600c89b898ff0e347dc8c7f15e1438e458906d14c62a5c19b840f0d0e1a148718a171422254c4b3835907b20f5c45780a51951438e3408baf0c8e1a4c4348af121c32174308901f0bbe417e28285f8800f0e4400345bd8032280a003d05f0c460cdc207906d219e2ec450b8a1112a6259c60e8dd920020d6454683d907ae22bc45881f9014a0b8c3438147123a247c482894501a20a343fb8775124216f400390db155e2acc3a2901e97632ebc3238337081e21743088e7d1ff603045d8506d866e103c83650cf8c460cdc20790cf142e28444a98967183a3764800835907b20f5c45788b103f202941718687028e247448f8905128a03441468775124216f400390db157e437e3058d52a19f2ebc32390cf11622ebc86f86931e3a295286fcbaf0d2627ac4348a8aa0bf285482f9093866e103c849906d9e9a285c508895312ce41b2849c8b114e62a9c51e8623066e27ac86d8c8321262b3a86ed0db11613d0e7a68cf31e85436e3428687066e103c4f58a171422254c4b3835907b20f5c4578c1f818632a24f5c6850d0e103c5d7888f0cbe307c46788f3170627ac4578337081e1fec17187f507ae1eec4b589531519307e19b8c1e9faf3f5c0684a15947e2aa459a83ab20322cb443488670c161cac39b873f159e2cbc50a8b32a1b31fdc5a950d7818239f286ac7730519434e27186fea1a3138c2f150cf957e2a9c80c8aaf219621a2866c957122a0442865c60316d5432626e85de910f0b9c232888680af0cdc50b8a1112a624844b383d907ae077c3ba828d00ae07fc0a380c506b93d2619b840f11e223dc48f8f49175e223c331866511d6307e80082b3183e253a7a4c337142e28444a9896721860f6250ac6bb10be22943ca8ce301fa03ec50a880900320102443c623066e103c32d8baf142e28444a9896707b20f5c45788b105c61a0434386851cde3d2430190c9152e298c478885d123e17e486184f7071a2bac44387ef0ec62bba864ca170c46103c1c882e312a60cdc6ec900106b2430c0fc85c1123e24844a2877505193d2632d8baf142222c43428687115e103c19b896707ae0b8c1ec8a1b1382285c4a989a71906188c63590531e922a5c53188f11706247c0a380cd06ba173c0ec90b09e930e447a450c7819a0d727a4c9a720a622c434388af05c6254c19b8dd91e9640041ac81f90196424c7a44e6f8d0a1a1c7378af1218b3ee48244e6f8cb62ebc50b89530c46103c73786051516)) (q (ReplayFast.packedGroup 6 0x254c4b3846518c20f641eb88b1195622bc0cd82e31706246c8618a2d15de22fc1c78ae2945b1fa43f687ef15da3ef4575497780ae0de4207800b066e001c2328a2d15de22fc57188b10d023304078838f070a3a6c5ca869712ee121a516ca63145a2a5c19b88b1195622bc34086870fea1fb43f7885d0c2217e466088fb15da2bac27e80f112661b0c42c80bb1372075411b838b170a2426641895c80af0de4005890908ca31842078337176222c43438685204e196c5d78a171906379c45790ab00ae2a4c42e861907223fea02bc3371422259c1eb82e307b2285c4a98a4f00f623c45c18947123e015c2db90b1028e07e4863502798c22cac1c890929e871d7437c4bb1881e0cdc4588bb10cb64004679ccf3175d2ec61d48bb1066e3d0c6308a3d14e6436a800c3a91a993fb6679835897632a9c32d80cb0c0e40e2484c379081e002c19b85bf1212270c341868708ca40041c8906d1762285c508895312ce0d647f683d8a0030ea45d8833707523d0c341840f142e28744a988e1149e43745518a6f21b53f963b18884928b2c8477e8b229213002c1bc800713861a1c341840f066e25142328391176241b450b8a1112a6379c4b38359070a0f6405280f71212065a712c30b0f6a208a527c02900560d724a2c6870d0622fc207833707523d0c52784651762285c508895312ce0d645ff900107b20f5c06181f9028e247c4a288af0fea1fb41464a4f866e0ea47a18683150e294455d846521b5169604b85a486f3002c19b800706f22bcc54b8a6311762b8c22c84031c4a2b9452786830d0a21740ff8ac70c320e3c7fd8cd112d23d2c14188ae83ff0e940ff4e2580160de457983d31c4a1a043418ae70cd61844660863f0bc206ac05c8fdd01c20572712c379000e002c5798a4f9176409a1bcc00b066e001c5278379151e2b0c59b8fe51652116420183a303fe2b746ee86831c4941ae30c8ef0a0870f1c7f8c85b1fe1408e1138ce89fcb22fc5af8465115e1fa43f687ef16b62d547dec6c31c171d446714379866e22ec45c83791c163ef422c840307460c3c242897b12f2254c4b483591bb240041ec88b1115e32ac0b481f903361a0c3fa87ed14ee2aac8358b8286f30de47f24ff9931613aa7f8c6211ccd3f9631183371fe2270c34086871fca116420183a3061e22bc24287f50fda25ec4bc895312d240041ac8dd907b20f5c052816903f2426a7f2c85d171e1fbc7f24ff18c460cdc5998a8715762c9456c845908060e8c4588e25915e32ac42e86191ff633444b48f4b05050de61d48e250752119445888af0d0221743f78fe503fe2cbc3a883789fcb2c845c4c615171138965998b2508b207fa527ca4f1c4a408a7ecc96f13753896003800b117222ec19b8e0b1fb2116420183a3061e22c4242868112f633046f38e249fb3001c00588bb1f7b0f4c58e8e6f8d063e1a705cb3f1b5a2c92653c3cb1501307e2c685b0949f002c00384651cde29645618a8f0b7e0cdc45888af19561a04343885d0c2233040788a4f15ba0e441c28ffb212a2e544b4900112ee3f6459488bf078e2d7c65388850fea1fb48528b83169a25041018e0b06b61abc6e0828d014a0f7a527c8b10d021a1c65588af15862a3c311833707523ef45af88bf1652100c8798ff912f625e44a98969149e0d6460f83d69f7b1fbc8214e6f88ca22bc00583d30fd219ac6f488b10d02184431e863f0bc2177c2b484bd1fba038406b8b6302ba017c045808320f23952540c85b1501349e30d8b6a942b39f47ee863e82df3f9431e400b800e002c44588c3142a2bc41c8816e8aab1ef437b416f881e0cdc0b78465166a349c32d8baf1422259c1ec83d7115e39bc458416f957e2a2c52a8af108f6103c19b90cf16823ecc3418c61175e11a42338a171422286c4a9896f13822ffc1ac9001151a07e40608b4b0aaa439c0b7455581821552737c2e31cdd28567dc800b142a41245728465115e22c4340886910ce1a4c7308baf15d6285c3828ff0942b412450a800b13861a0c7de90cf88ca41b42df8465219d43fe37e8a610f3143f653086f8a1f7135c37e50f98e861aec3e786f8827f193c09f50f796b21aac5a550f388b243ae20188f8a18b1b2c42c413f827e18b2005c00b138542fe35d8ca8a11306bc05f50219fba190a7f2c1af0c8524960e288f112493f760bf80b501cd002e0058337000e0f4c34086831fba2bc45b08b410cd618fc09d8465115e3f947fc8b27117a2d743f78e6116a53fe619b840311f20f644b489789fcb1a0c5a0868115b60e443098ff9129e33445ca8ffb0706217c1188b529fbb1a040058fe51fba2bcc1d58e6121d22d527eec6030d061a0419b83d31fba2b9c7dc8ff91cc2253c5758b9508ca2e3c65983829fbb1a041d588670e6e1cfc2329021066e0f4c3358ff91bd218fc31e85df0bc2253c09d856902fe2e544b383d916c6100402f88a719ea3f727fcc66b1bd2177c2f0863f0c7a03040bf80b502ba12f42b48359011601f4200854b1726229a548c33715213f767db8e6104622d42654c74719c50a0e19b835907b20f5c062819b1951002e00589c30d062b9c595904b1681002e003800b0506270a7a0c7c5114d2a462068f4085070a0c57886931fc9102e8268b8285071a4c141840b1ff123662b288ce88171a4c7ee83a90d0a1a1c3408647066e) (ReplayFast.packedGroup 6 0x292c8d5cde723530e148ccc0f1180545ee30a917aa31b1c7c8c2c725101209028bdd17b10f6005400980111c06008c8cd8bfb14660eec51d8015002600441df89b922f60d0c51b8455071a0ccc118838312c22f243ae8ce9148d45ee8bc8a3f10aa21fc5fd8a33068628dc1dd8a3b08aa00540098011071a0ccc60f88b9140a196c7fd8c8323092fee00a801300222fec502917b117222ec8cc8a2b0c3246348d2c063006200bc8c846ad8d5a1abc46551998c2a0044009801517f628148bd88b9183e45e451f80cb0022004c00a8bfb140a45ec45d8a3b074a469445c802306661d743b48751148e26e44f78203061e0d6c4aa88dd2331469e032802f006609ec13f82ed0659469600a801300222fec502917b11721cac30a8c1ea2f721548bd8c72a3470f24441517b8e560044009801517f6281442a83330c2a1d743b487510ec6220c52389b913de008c1c682032346274c681879d114210041ab917b12aa08c451d88dd061e093a8d1c38d22f228fc199893d188a0d6c065908714760c3c8ccc231049d2fee00a801300222fec3ae87510ec646628d0cd450bfd467e3f78ed6a33b1d4c8ccd1990045465e8cb802297f721545fd838d18612fee42b8eb3148e45e451f8855066600d401780150026004430a8525110a13a427b89ef0d5246740658a2b07920f1c4dc8a3b04061cc420c823117f60d5a8cec6a9002a004c008919d1372080c3988bfca33b45e451f8333078a28ec20c835912a6285c32d91849d9f3b3c1ac4a79861e29e28cdc75114954666523919786f627ba8cac2030e760c3c8a6897b0909464e1e08a2aa32304e409a81a5039d463e3df8790a31b21ec60fc035005e019c2928c1f0a5125464a8869ea3171d44390518986f6008a8c3c4cf099a2e628c2c0150026004449d89b30686353c4fe518391fe28428c0c80b1f1d45fe2ca8642a2fb1884098517b8026004421e842d069945e63088ea6a2ef06a40e751758f72106c44a4e3f840a38fa8b9c7c90f8e01ba8b8c3c122df038c1b7516d80d601a43f2516b8ec614a28b4c443088a01ba5fac8a1113e110c2228bf49a0f228444f86f9031e341a8b3c5b30c92355a8b2c1530c85458e50b888ea2c326844ae515f858e0ff28aec85507f20ffc1628450a2b70fe416283fe98d31cb43548d03046231a28acce2f07fa0bd47a7515784321be28aac4190746080c8a651538d4e44bc36c515190b202dc1a48044a29f1cec35587ed0db2444e6e28cc913e5390e35591131c85453648989530db6452e4268356a293155c268504fa2261b625cbc1fd172d3a26361904e9843107c4c2c7b9111d12c6357833913410dee3d786a90e5a1fbc456837b0e0e3a244ec89f50d2a20821bdc7ef115e22b439686a90f5e00f42c2914913ea27cc48989d919062fcc36c8c2119d222342588ff90ac2075c4c288cd09a216dc1bd8920a2931fbc4568585007a22bc8a481a10e5a1aa43d7910f1042235c4c7914b0db22edc50c86951119452e2c284b109d545263f7872d0f5e0b9416d8ce91b62208a8a3c3591872173a8a2c3b918b1450e0d58100a2831b143638a00a27f161489ec1a1170544ee061833b06b1326e2f085e3031e326a5f7cfa717dd44e6026852497471ac45d14f8f90ae3e3a89bc4df176144d600c801b00811a263448970a26720043905131968a3bf45a3512f898e177a896c5b30c5944ae05980e6a19b0c9442242af83b20abc1464a298e722ba20edc1db040d042e0148027021630748668a28a2531acc49051278f5e2082892ca1112de18aa891c9291439448661f89269a9b0e946a6511f88b2309288ecc251675446e39d8e42982b216c60a51198fee22ba721c2031c85445e4568db30fde2d3a88ad02b15d9444e5db88fca223080c128510f812e0254414510d88ce327a64ac7d91929442e2b18203155d439e6ee8b24a18f23dc472804884ab095412882d90625429602d899ea12b0cdc20690c6a05f1e7c36c502587560e8c5934b63989e338a518c00700162b7c84a90e7214a40bc34086830d0e1a1457d885d117e2bdc22c8a9b14ce185445785f909ee2bfc3fb87ff16022e0c5188a1d190623848838ac9072e4092518ca9b14620f4c49d91050c8e197c32d863d0c7e233c57c853f05562d8c73e502f917e40ba884c85b0e962212883c3af21e14296873800b1606270c34090a4a20b1984881c4131121429642e86150bf213dc8525101882243f63da888e9c3f1a7470f888ca1cf002c2328b0521ce2b7c39e873715fa2bfc654c6bb189e32a2873d0291609436e1298251056a0c4a84ac00b000e2c1c84a88bb11722bdc5818459205e1a0442e86150bf213dc6128afea1ab1d1437c50cf875e070c245509580162c147dc800b160a2c1c84a90c3a0922be2855c6c30f8a1d1c87e8792a12b002c0038b0515be425457e873d213622f458189c30d023984852d03d15fd426e7dd8866a12b002c0038bc30cd6225c57d86831bba2bdc45e88ad16061fbc57f8fe18e8e3f82849ce1f0d4141e630d90d0a0db23a447750398b661732813c13b07b93ef60e081770d3d2f0e2718bb18c1e177a051c0a301ed2e160fb8bc2949f184c2f04a2d8cd617824bbc66b16d5077e0ef90d486f3254c1ac40578c4229b2005c00b066e001c1bc840f00ae2a5c531897715ca196c5d78a171422))) (q (q (ReplayFast.packedGroup 6 0x33ec24581d7060e1322047ca251442005400980250022192482689b10bfe17f42cc868f011e0b5c67d8b82806b21740038103069e00d2529c0071d65043e8bc8a3f0c0e032c0038a3b03860cd41c7810f14a6243a60fc6471425294e5ca8d828b87220c43f875f079501961ac8953142e353a01ac88310fe1da41e54007800e004400980150b8628140328a5711763c340198f0313fa00d401886151e6627e42f183930f3a0cd452e80150026004451f80cb10ba220c43f8859078a1cac37186a71372291c1018d4906b5170e0098011002a019452b8a3700ca295c2e180150022004c3018c1f148e294c30389f8a1231d448cb4c1f90ba00d401780330eba307a2e1c03300ca295c2e18a47006a00bc42e875d0c2a307e37f852910fe20ec60f4957878e3c6a2e1c01300220054019800700ca295c78189fd066a170c4e98bb7188a28644ab89b90722080c1ad80cb2121255e00a801300220f144ab80230f5e363a2e1c06514ae170c848ca2b14a70f1c00a8013002218845178023183e0dec8cd4a2f917e1d8c44445c38026004400a8033000e019452b8f0313fa170c525885b212226e43a88a2f0f3a1ebc3d28a531402200436191d10f2528be19a83930196080c517835aa123032c1c98335144a288400a8013004a00441e28753235a008c3d78ecf0842107c517835b03fa196c4468a17134e42442e74a2f92a6285c6c745c386f6294c2e18a2f078a255e3b291ac8b871aa40658393066a080c11887311a060d6c3dc87b712aa253c4ab895317922e5447f89c10e120e0c2e187fd234d01960038a5d006200cc0328a33084e0dca8e8c29f1002090439051cb84821ca2032c0150026004403291caa39f1fe447b51c9806a00cc8e451cb93722ab4523803500663bcc8e4c72b0e6e47428cec8bd114143f62368385033e22c2843c7b720b615844464f65883e43f24b9c46d01ea0e12032c97300ca3c743058a2b0ece3d92032c39500c9019e35e86fc80cb0054009801100462de4523888b00ca00d403380330ec21bfc3f186bd0df525ce00a8013002228144b990df13f134ce34188b10c5a114c09d83f892e70e5400a801300220f0c4b980231a66219a68cc617026925ce003842d005e004c0198327235a25cc13a874f08de091a4b9c8bd1a31002e30b8138800f002c0038015002600445018a05239627f41ca904912e53d961e191ac92e7004c0088015239627f41ca8972946f45e450440078c2a004c0088015001628148e588bb146e217444183c5000d065e331888c801728dc232833d144a288400a801300223d944fe8c61081e002c6f48baf171e285c50889531bce259c7a38cab07b20f5c1718b831236471c52b83c510ba065c1c98a2b210e186445f8885119246720cbc359070a05a40cb51c7a392473a7b2ca5d0062005400980110066471c1b88a03071a0ee47b289f8a3af0e5482451d5896614c28e9c965070d473e00a80130022473c4b9ca091b023a9a211c8d512e6108a699c72b006a00cc39c87331a6547466988a4a9c871cec72151c794ba00c401991c6a39f472482451cd873e33ba8e5ca5d006200cc21e8372a39329741c683951ef628ca8e3c3bb06e1471621383f6a3870e3413a51c18fd61ac463251bf8ec21bea8dec2f106553d162348f4499f71fcc67d51b3891605c42424c898fe632225fdc23d06360bfa52ec0150026004452e8a0317f646cc43251bb941246e63098ea69d67117c51d4bfb802a004c0088bfb0046297450188570e561ce475951a7944a288401288ab05d23b048d3869ea36f0a7c3c94de9802a004c00886470cb637a450451b58d023e1a2e1c84b144a288401286630cca170c36c86dd0f7207ec6c44bfb97f646ce00a80130022297450180350062180c2f18605147d46c640090b497f72fec1c680150026004452e91af90d2280a759ceb3148d469e0c98ba497f7004c00a801117f627f48d38a092362281c8d78a5d1406355475351b1802a004c0088a5d14063a9c3018d58a34f004c008801517f6469c4fe51ad805e00cc8d651af802a004c0088a5d1406215c01780330e563acc523873d235d469e00a8013002229745019049002a004c0088a5d072a280a752c4f7149539660da81af07f52fee00a801300222974501833300ca018c018802f068639642008bfb234e28ec2268f87073646c451f91b30c0618245158139026a06e40788ea4a3670054009801114ba2dcc50151b1806a00c400a80130022179433586831361469e00a801300222974501802f0066469c5048ea70c0621a4432839f0e5646be51791ad864e09fa8d3ce59087a018c03385bf0cfe0054009801117f60d0c51b8e59087a281420091a71956270c457833310ae28945108035004a00cc8d688911422259c76583d70276066c171863f170626c40a185b311fe37043ba8a4714021ef437e51ad802a004c0088e59087a196c50251a7868628dc8bdc68113852fee1a18465146d29765fd8a33068645ec72c8a5d234e019403188b9117e11328d3ce0314bb2fec5198343146e0044009801522f6396452e8a07087a28142009179147e196c4488a1112ce019c031867f13863b2c3408683027618fc4d84a5da2f611ec00a80130022008c52e8a2f0ed2469a52ecbfb146645ec72c8343146e11542008333072e0c3c2428a5d12f6) (ReplayFast.packedGroup 6 0x215c361836f102a06343cb91cd0ad6302c4dc51db85860a8a8e4c00723b53ca600389b1136610f45d48041008a0db442a8f2913853cae8158a00972f2ea441688bb140610f4795836d000e2ea441688bb140646b421e808512ea2e8479582d106de47244e38219192a0cac0c284a293632ea48d68023087a0d0c62c836f000e0d0c0418975172e229c0c689b11402477422988af0fde27bc8efc6c31e5d4776003834319460fdc8ee815e9363001c4ba87ed1b6622bc341845313620fdc8eec2c317592e5e1a18ba1172e1fb45004ba9800e20b48d68023087a02141dc8491175226cc1a191dd07ee229c5d08f4ea3bb001c1a18ca3010625d48ee818302be0fdc5d682c306e52ea60038043008a11945c78c250fd21fb44f7885f175228028eec00701060634074866b1362057c8ee482d800e46b421e8085105a477c1db832b059a22828efc007105a46b421e808512ea305c4508ba1059a15e4195806f0fc2063410c8374905b10f44518007087a20b4256897523be3d4c8d68083114232542bc87e105a20db41ba8855039a049c7c4482d887a0eec4168a02a3bf10f48ef84ad0776280c60b882d905a22828efc43d0312228a8eecca323bd46b68ee83bb14060ee44fc83b713720e3445e843d0c1622843e791ad138d47960c481cca3c7060c0af51dfa03a26ca8eec00712ea22f421e8083010a4774193832523be22828f0cefd13dd477e0038cf50f9e3dac0c688a2a3bb001c45e843d144e11e42524e91876e3a4289ec57f2279472601186cf0e721f744338a010fda22bc232845f072a26cc50389fd068610b45cb4f2b97420d0c4d9846523ba20b422288a3068626cc232885510ae2e8450091c9000e010c41c88bd105e1c845038d6f13dd20b60038ba11402010c0228085010e3cac42b8855068626cc23291dd0ce226c43418efd13de1ca4392882d102547760038a0112ea33d48e4cee700453cae003889d0af225d48e48c9519ea01bc4e3802305a21ce4795836ca393227433a818d14120dbc3028d989743001c3e2897517261efc0118ba1140e319c00387bf00461fa402180452391476e3f487ef1a7627ba8ecc36f06e60efc10f51d18b6214825d0c007088a020c0428ba114060eec45d88a303120634253836f068611e25d0c9c70e72001c4328ba10c0621547c451c98fde27bc8e3c6c31f87217c3944ba190ce38441c68fa714112e5e00380851e9e2e8244ac4191129296e26784cd172d023e172808e83f72fcc52d81fa973308bc7e18708840308040fdc1fb173146ee0fe833906b522263b2888899e733cc5ff51b98d8620348db51af8f72106c44751ad8e7a21b28d3c8c71141469650b8b8aa3371ce44364415882a08141af51978c8e353a8c9c7ef105145de21080c706bd410625384a3107a2302811c45322313ffe27985229ef7408c13a4de98cb637a2753c7510a4537a601a884f1aad376e2318ba49acf22ec4404a5d8c7a295e2ce8790832b064c0ca88b0949727646b14a47861e106476b4a3b911e28ce64189789457191c44641dd8fde1c32019c7610dfd004e1728012802b07740eb835680270b6424240118d7a359a003c0150026004400391c7140500c61a085b713410096352857f0b4d001e30a8011002600540128a33148e0cf44d98ddb140a292c0038a3b14ba00c4019845f06e20dcc6f48401112228744708a2b090e295c0e191929bb72974018803317fb10cc1b94a47800e28ec22f8a47149700945198a5d071a3dea523c0251466001c51d8a5d0062005400980110066291c6f3897b14562ff2523c015002600445258a03145700945198a5d00620054009801100660dc46ed8a2b077a26e4433873d2392291a6edc0071476005400980111bb63a9c5044a4b87060e140788025146629740188015002600440198371077e26e41188c0314953b1e32988909d4b22e466d4bfd94ae0dc41b983c1080241044fc4a3f8b66194c2e742b5882a3ffa031c41506ae0ad4242402f8cb62eba012c00714760e3c0128a2b002a004c0088ec7000e00945158bfd01fa018c0178031026245dc2fe80251456001c8dc8a3f14760e3c00a80130022217475251798c26178a5fec0251456005400980112376001c51d8025071e45e40088013002a001c51d845f00c6073c0128a2b066a0e3c018802f026203c41c2895d116222bc3408bfd1d4b41245014bfd9992001c0128a2b234a0cd452e80150026004442e83c910b217e44dc86a709d226847528a01197e1b0c52389ef04061cc48228bfc9d4b1fdc75251799456005400980111d8f180c30c91ae9d6717cc2904d95925a081a6c1c5850e0d0e0619a838f142e28744a98de711c20d5c6ca83809ac325e46418d4e926724cc11b4d49853e1e6a62fc2fd08ed294e4a98de711c20d5c1c1824b146f10642424a25882e3b1a510c38f08aa3582264c0f11b05043e3a9888481eb1334468408f919a44fa032c45f1849009600a80130022009486f8a02804b001c51d845f004900d620c80cb0cb60192012c007147600440098015004a281420c8335071e41fc51b40258c2a001c51d838f002200540099179147e294c19a803520fe105c20a88b90046181c065885d0386043c07880f501e6023c0128c5f0d3d009619a800714760e3c5128a21004a26fc4e289a712a6379c470835b0706)) (q (ReplayFast.packedGroup 6 0x2a546b68a0f1582027404c838d075a0ed454e8a991ceb08646dac76104fd35b65078869158135963db888c81df04b40774d359562283c56086c31ac91c6644587190c061e0e5078d6c8e332ac45078ac1013e027404c805f0e561ce4397873d157a2ad454c86c30d8e429469a88430e3209f413c8223076e230a374ca0f1582018437486030f062ac46da88650e7a2a64307907f1af136d65078ac10dd2180c3c18ab11acb367455a47838d0222b435d86bd1ac91ba63408783157236d43c1809f013a01fc0408e7515621aec3ac86e9247939d63c1888b00be018436787e50e2e283c73c8ac08e2f283c560809f013a0264395872f1086149c38b8ab48f071b0c55a86bd15620dec55e86c90d9625d4429809f013a3e8473a85df0bc202d40598643180e1e0c3c48505108539d63618ab50d7a2ac45078ac10e5e39d2374c09f01321d6437485230bd214a2852c05f00c21b0c35d87e49ccb42942d34ded933a169a5c0c7af170132be329888c941f18541328a0f1bda2af2507c265195e2aa42ef809f013a01fc0408a0f15621aec35e86e50dd248f2507ca0f11722b1445f8265195e2aa42f088530ec622141c6923717b2399491d523790a601841328caf1552177c25f86cf0ec622141c68a0f11722b1445f85e1013e027403f805f010248dc91d89750d961f9491ec817108548ee5628aa500fe01f404080d701ba2a5480681c308322e2c22f92399466121a91bc853013e027403e80810f3a1e944218ab90f121b2c4ba80b50166190c74ac6910bf932be04f809900c216fc657907f1d2a45ac55e52359a36210a8a9c65b179d3a561328ded9bda3a5283fc4bf09cd3a5674a88ac9bdb214c03f807d0102018434085f90bfa1a0c6a884c31f9e152c31f86cb017225d2657c6bd0d76027c04e809900fe02046578abd0eae205c42186e922d537363408db299af056c3214caf8d7a2ae46578ac50eba1aec55a87eb0d82027c04e809900fe196c5e78a170a52149c4ec86ed09d2335c54c8dbb848e09e266bc6a70e6a1c1a657c853141e1d74442838d0d7a2ae435d8ab504ca1a9c04f809911762a946578a990e6a0c3c29485270dd213a44538c29080227744708cd6995f0e3436086bb04ca027404c807f00fa02041df83c9048e403454a845f066a09e483f86eb1b75283e429887f0eba214c441838d10fe1cac132807f00fa017c0408061156248d455e8e95246e2b14451889f08021e743f086c31bda40345078aa90bc2454c06089d30ed231146e68a98941f2ac4040807f00fa214c43f8883246a2af41329237158a227c3ce8e9500be01843f086c31bda403455a86c9013e02642df84e70ed2148454c84e91a0632bc5075237a46a2af4558837b1bc62ad291ac853197537b65588ab507760efc5528a991b8a36c46f65233813a0264113823115320f143b2827ca4633c54120472790a61c9a917c0e30bc1213636e884d06b548b63e384db0f22166c262522b864e21028f8c74923e148a62208b92a44f10cc77f52258f3e1dda911ce9f1625488600f80e8a43f0a843cc521986e20db40c59218a43b0d0c1b68431885e10c4037521b868a1b041b8836d0df21bec0c5857724330b4c0374c9f8e72219216dc2db193d485e3a98c2ea42b223444887b3082623aa909c85507f20ffc0c782c500dd48461df83c1009d483e0a98190a41b1b0437e520b8c22177a7edc579031e01ba2dcc5b91fb548261a1916ea40f217c27b8c19216a1c9c7b880fb0d8e010a902c4351141480e451889f086e33d2900cb93088a228a8a5c91312a6452c36e51ff8e9e47f611e8720a3f7398460c81b3020147e645e8327109147de8fb88910d271a4c43451f7943a2384434869b090d2ea61a28347175147d64578cab032a0b745c151f3868e1b0c42a83451a760d0c7c7856d097a130438f8729048239148f8c74f0fcd27b6016802b0dc11eee02d89ed0f75342e2328b8f07061fa468551ef81ba03940af517fa2fe18fa4fcca950032006c00b89f8a2e70cd41c783829f9b062c0734bf595be2bfc5818af71f9a2bd2186c30d1749001e0038bf497df001c5f75169800e45a289ac007226932560038c94a2a3001c8b94f53800e3d4a7e9c0071fa5341e0038d069937001c64d50b7800e4542762c0071d8941be00390b69fa3001c7e84d29800e34a27e3c00720dd3e7e0038f9e9f5f001c7e34d3d800e34f27cbc0071f2d3ea60038fa8810b001c0424f95800e3e52041c007010501060038040810f001c0434043800e010a7c4c0071f11011600380449a77001c69d4f55800e3eba663c007198d289e0038a269d7b001c75e47df800e1f7a768c0071da13ade0038f549a5f001c75b4cf5800e33d2642c007190934b60038d2c9883001c6204bed800e34ba5d6c00717592eae0038bec80df001c0374ba7800e2e9a5c9c0071725239e0038baa882b032c0e191bb082a044c85988e7009547b63f48776a3d7063c0c183faa3d315b42a551e78c3a039a8d6c00710aa01040228c069e5718740984ba9800e21545d44f298ad21522605c45f11692ea63088f88972f06040ae49b18e7e1ce44dc8219138d20b60038ba9105a22ec8d68023087a020c04289b1136611e45cb8f2923b6302c79551dd831a19e42ee85d90a41302e4538c0b21721e4a605c0071406008c042808712ea) (ReplayFast.packedGroup 6 0x22128e1c1e5043d3f3e21988a6981330242904f3f85421e4a73cc6030c0a09949178aa89ce7038c1b94e41883245548b14beb986a33245f54e27803a03b2711c3bd0c3a038c4ac4ddf8c1636726ddc1c306862a84204839908aa48e44474dab813a026403f87691b752fae79f85cc9797008427346af866a0e1a0ebc6af03ae1b6a4c4c98909a101863ff88af05ca30a202fc08100fe01f45f5900d17962b0486f8a951cf22fac5e58ac100c22a94367805f0e561cf454c83c31bbe36aa5f5cbcb15820184552809b0132388c5548beb10d20e341d08e26930b187409c4411882226125f5c09b0132180c3058bea9c472f2c560860500c22a9404e809b1ce6109c7118bcb1582327c55e86e908a639044574e7397962b045508605193e2af43748b8f1c831fa46ce923e9c6b41245604e239b32128a6cfc01f01cd2f2e5e58aa904ca0184552861b1bee2ad46cd8abd06f62b1445d885d203e39f490588831c6a14146034d9b917e380a5e5cbcb17f337dc55a4bcb80c22a9403f807d0102388c7398ac51c8240345e58abd0e5a366c1c683c5078e2a6454a8231066a080c5fc4d9b80c22a947398ac51176027404d8d9e9797020403f807d00c22a947398ac51c82403445d8d9b1c46027404d8bcb1b3f12b42168d9e97970e341e28a9924660cd43988bcb185139ce7118061154a01fc03e808106f62af445f8e73071a0eec1e283c7201a2a6454a8335040648cc3988bf99bde2fe46144e73813a026c6ae84aa9c470184552809f013a1fa43f78abd117e470a710c5650abe1a92703c2b7062137a634384631161377e924822298531aa43844b85874a37a254ec1e3043d01866338a9d156a01843f482651bbe381c55e87ed157230a40308e07157a216c1328b8515320e5c22f807f00fa11ec23b86e9010240345188aa11c4639cc3c98e21114d39ce42d86e900fe2264918918a9c47227c451879d080246526efcac1170a2a646afc397203130a603e807f010239a47e78ca10d02217c6144a9d80c21fa45c28a99072e1fbc55e8e731172388a030c06108be11ec54e8ab91dce2af4457809f013a1fa43fb8843108a2ad43a588c2953b01f403f80811cd23f3c030845f0dd22a7455e8265115e1fa46ef87930a8e490c6af8ca0953b018422f847b013e02746278843108a1d8c4614061958a2e1454c839708be1b3c02f80610fce313c54e8e23a4822b0254ecb8515321e7471191a51539470e3b188469c470e5c10183350832388c5c551a584ca01f403f80811cd23f3c650868110ba30a25c2c6cf0dd2027c04e809900fe017c03091c3157a319c3f4924515821d94423884311721e743f28ac5170a2a741df827d2492091c8f98be2970b117c5c291a4a493027404c827f03c609f2923c27f04fa078c1115245a3862af463387e907364902921c07d00ba490c00e82a102b9490e03f805f12ea056c15152418dd2219c397923fa16a2ad291ec7bf113d2e166f3895304ca027404c838f066a45cc91e8227155209e45c28e7ca47b379c4a9809d01320e3c19a9173044e09e413e81f7079237bc54a51c388be22bc37487e90fde2ad43aa8ce29a73137469c519b902a1e4a852c01d02b93e8620e8e8d8cca2242719c09b0132017409c8137016603b2186c307061938a6315888d0a561e743c84e1b8e8a2202709c453189d371e3fa8f0a9afb084c1b94d7988c233926b6ccf1147d30a6374863f10b20d0c7464bd98812223a507c0e906e5229620d84848aff15fc2c488208e23151c31e46e9914a35b455a80610dd230a483f809f013214a43888520914b283c54a8d6d156a2f6442988a497b335b455a80fb17b1283e3018d6d156a01843748c2920fe2ac45078ac1013e026427b8d790a462a643a683b523362af26b6ca0f158230a455486e9156235463978e109a6b06ec34f4c298dd22ac4040807f00fa099430785e10f0612fc61486cb12ea03748068a0f15821b0c55a872f01ae3bdc54a4c299572183c3748783098e283c5608ab1013e026469a852709d213dc55a872f18522af43f5879f1c3530a63748ab1141e2b043c1860f013e026429384f7156a1cbc27484c70d4e30a44eb8cc90db2219c6be839b154930a63748ab1141e2b0439786a7185134d6132860f0bc21e0c25f8a0f1582214c3958505180e02cc5ec897503d207bc69a87671532219c1d583b51c262a7269ac6e91562283c560809d01322af43b591c316f11e0e1328bb08e33027c04c84e30a451ba635d86bd0dd22b143c18719157a099403080810d7a1afc2a58ab91aa236ca38cc09f013a01fc04087188f071e0c3ac8abc8f0738cc50791cd15811c663e7923c8dd30994374471782b60ff2374ca0f15821ba438c87170c0a2aa45b58e6115622ad47148eb88e2f1c645078ac1111634d45548b6b15621e0c3978739156a2af485287169a6b34d438c86e910a635b435f86c112ea02cc2fe4d6d941e2b0438c80610b7e41fc6e388649a6b1c645078ac110ae1a9c03085e11552181432d8fa1152a35b41c683ad076a2a7454c836f06e210040fb8219156241fc6e388911a6a285c55c891324771e9436d5237a0922aa26b6c7190bc22aa45078ac10c0a35b27d0c09b0e3217845548a0f1582181404c8d9902713a4604e809900fe091c1cf839b072a2a645528e9115391c6638c86030c2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9401a42b587460ad255ac59d1f212ac639890f4955320248ff4aa1812e44f254cc03d227d2a563638f9a922f1b2c90f44b3896645220efc2b303bd225617990988dd307948ed45db8172450a132c6c32281027e292858d0a51027602e8019002e006c4f7409b80ba006400b801b140d026668f808180ba005c00d80191a7501fe02e8cdc80fb00647e3405f8c0a21b202ec26500be2ac402e875d15821d6455e8747156a1d842ed847b1f762dea02ec2650bb60174040807f00fa40341c78ac11b02017402f8ab11ca20994040807f00fa176c806838f246e2b0202ec05d158a09942ed805f15621ba404f80991736391c55e809b03ee1be46b48ab9013a2a543108e330a4e0f242748a99061e225455a87351c6e36c470c4895813a2a542ed805f15622e6c3108e3307921ba404d81f70df235a4132805d158a391c040807f00fa11ec42d8c15113211dc5188813154248c4390409d8c2a0272264c9171359027608186e900be2ac404d81f70df2099402e8ac5010201fc03e85db201a2e6c554847b013a026442e8f1b1bee170c1e58dab113209e460281eb08ee0fdc22f81ff1541026e132805f15620174562808100fe01f42ed900d0dd2027c04c809b12f6132454a81c314422a8442e861510b214a41a588948993017c5588b9b0bb62fe204dc08100fe01f42ed900d00be2ac45cd8aa9066a09941c7809b0132254c6f3835b1bde030454a8621099204c26f2c85d21592fe63108e3307922a645fc805f1562391c55e8265061e020403f807d0bb6403419a838f0e6a08c41278935172a368202ec265010201fc03e85db201a017c55886e900ba10643ce8e750df22aa40fb865b19fa385a552c3a720910996040807f00fa176c8068265154a0e4c54a4aa584ca0e3402f8ab11bca2b043ae906a84cb020403f807d0bb6403402f8ab11bca2b045cd8aa90eba2a9437491a5078e2a5419a860701960994562805d0cb61e7437c86f703ee131c81d8dee84cb37945608aa52492099445d92511542176c5185251885a228a8d2cde5234a2b02924c05f156237945608aa51cf30f1478d4de59bca49245544de58c0a020403f807d0bb6379273ac05f15621ba467c45dba4a22b0473c85db1cf20e3402f8ab1013a026473a52519cf20e348d2c05f1e362ac273cc05f156246945528e351cf14926132805f17862ac28d2d1a51cf32b04434805f156239e45608b9b1552181c54a83c11e3539e63058e79152938de3ce8d691c6e208a920c4191c2f0e3c70b523f869221628bed1051fbd4006341864d0d3935a602f8ab10f3a1f146b44e91803a039a6b4c05d1589261630b852880bb01746b4805f156226145608e3587763c6a6ddc757181d26166dd8d688bb70e7c54c405d8bb62aa44c2805d1c6926166b4838d154a017c558809d0132261456083b11532086413f8e0d8e5634524c2caa5130a0e5c54c4d699c1a3a441c6808100fe01f480685db072635a454a4e91810201fc03e900d072a2b02706ce0d1582017602e86e91caf217442c4e0d8bb648da02ec5db155201fc03e808100ba2b043028dbb1bcb3c748064dd7872a40326ddc5db1552181402f8ab1013a02644348865071a0e7c3958e0d153125d62078ece80bb0ccc2ed8aa90cb601fc03e808100ba02dc1a580bb068e2a84806840f1126285c4a98975152a36d6065839306b125d604d809922f9017602f8ab10eba01741a18aa11b6a01fc1a2824110aa1ba44ba8abd171e1fa43f78721156929e62048a7892eb21546078aa51b762a541c0c3c120d501766da85db1552196c02f8ab10dd201fc03e8081201a375c02e8a950c0e032c1c086fb098e40ec3748db51bae017c5588a9900ba2a542ed8aa9010201fc03e900d07021bec1999001081e2a8444ac34909ae25d21c0c05f1bc901762ed805d01da36d4040807f00fa403454c8aa90cb6026c04c8d69078e2a9420c889522fa03c422f83809b6b176c554865b00be2ac404e809900fe01f4040875f130a403472b8aa5078a09fc0fb888d142e254c7488db515293a461998e6d872637ba72bc08100fe01f44c2900d00be2ac43af83330bb62aa420c8b8b142e254c72b838d079200d454a4e578666027404c827f03ee0e3c1ab4db5930a0f246b4c6191c65176e02f8ab10bb64922602c05f1562027404c820d03da09e24c2c05f15621d7c04e80991ad11e0e1fc87198d0232922edc719010201fc03e85db201a437c54a47198e32490402f8ab11b6a08347488c0500be2ac43c192411b6a08344ba80d7130936d6920805f1562027404c8e6d1b6a017c558838d025a395c4334e6da48226141c68c0587862a94040807f00fa176c80683350832301450b82651cd93016040807f00fa176c91f4985813602644c245db8f06490402f8ab1043230142ed91bf81c60ef41b845db80be2ac454a860b0bb6395c43245db952a182c3c18c0500be2ac49208219237e176c6cc8370a37f017c558924104321ba48df478380be2ac426e87829ad308646b4524f881e223a925ce7d0166330238cd24100be2ac43a48718a483017c5588a9924821cac9258ab50e3313dc38c524d88be45ca925c05f15621cdc924cb9b158149160f68240a48349045608a9924870e7c433524180be2e6c5584c53844e314a91fcb8b2019474e386833523a62772919c74510b6) (ReplayFast.packedGroup 6 0x190c72a85e4a63f134c291856709894b36037893125994c761059140a63715ac48b53198aea24c298bc859068a0d1c022531590ae0dc2989c613245d4c46309930d01c617842ba8ebd22d24c3e10a8374a61b038c8bc530b81f61802984c6bb0e921c8296dc4f725b54c1e17c8240a60b112c29152078e9a481a981c0fb017d4abe35d92aea6031aec3a39254a227446c3cf9112a5ff103c927912307b14bf62078f3aa3ff183c8ff52fb8bc63cf407352f9863609d297bc1f31e9d4bd627e8044a5e7106424352f19b021c92977c4fd0e514bb61778844a5d720344058f80a5d3201c4048f80a5cf24b447752e58a8e4982971d14307ed4b8627e84ff002e011295dc40921ba4aec4bc52df831a03a296ec6c70d8a010296dc7550e454b661098370a5af13cc2fd52d5900a0c7442152d383da079c13c52d18af222ec96884a9094a06241e3806f058e27c41fd52d18af20b34037818323d60fe4175834906561efc15252cf878a12942538321031201ba8e7c7fb239d4b3606f836ea5970e6c58f51f5907a20e416a4931887610e403748d99cfa482c0c5857700dd08de31f863d02a614fc03740138832004c242835700c6092c11b8931040d0ae620c897b142e28dc2438b8b1a9e0ae48fa817311b133662428cd906ad4b2642e86110bf12fc621a8bf0a58f0e841cd8acca58b228444f867322d14b0e21e885506da228460b82d10af21f82960c20d0df54afe68d8792a57b22ec7e952bb9906308a95cc30f219d4ade105836ca56b228c44f87d522d10a7614e8018a5670ff40d6815ea56310ac214806ea55f1d1c04c52ad914e4aae21b92a9886a01ba953c8a3113e10dc64a43cd86da0f341b952a58d5636143d28bdca5470e5c19f82291b414a860af806f035a10d494fc29507ed4a761c683711f714a6e4018805002d4a6606b8a4ea52f4a5c574873716894a5e397873d15d54a565a6873d15e548a63248b4080bb01749144fdb80ba3f6a908c05d2421484e02e9212a433017490c521d80ba4872901c05d2405486e02e921a800f0174003516980ba45a264ac05d1929454602e91509ea701747a94fd380ba3f4a683c05d1a0d326e02e8c9a9d8b0174762506f80ba41ba82ac05d20a93f4602e8fd09a5301746944f9f80ba3e7a7d7c05d1f5d34f602e8d3c9f2f01747cb4fa980ba3ea27cac05d1f29006602e8018802f017400b401b80ba006a513c05d144d3af602e8ebc8fbf01743ef4ed180ba3b4275bc05d1d6d33d602e8cf4990b01746424d2d80ba34b2620c05d18812fb602e8bec975b01745d64bab80ba2eaa027c05d009d2f6e02e8bda80df01740374ba780ba2e9a5c9c05d1725239e02e88e6a5270afc21151e387fa0fdc0d691e2978f16d42db8bc6a5231d3440384f50e454a3e02e807d002e006c00c80450e454a3602e866d0cd201ba945c0e303121782944c3a716f548ee355923aa50f0b3c11152858d7e1b04501528380ba45a4450928185a20dca2dec05d003616f293fc8cd119e0ce415a527d8aee15e42f2527b80ba08648ab86fb0aee486293cc45f164949de4299254886301742184bef80ba45bc1b88bef24eb0b3c939c18f089949c616982d106e949be878926d94662f627dec0df07723daa732c69d1f7a3992935c05d0ea2148c28f8621009d49a602e8b930f2543962fc86010c2e04027abc05d003643922c3c1831f8d11f62fe84258166040215bc1b51ead06761c882310e621aa410186dd1392274c5fb8b95127a3114614870b07060e1c5cc824f06ae0d6c2c3819d056e11f40ba88f70849499e42a88570e4a3dc4932c2fb0481498e3348642a4c31e643c882f70545497e02e8019002e006c4d9525d8f221e5c36582f50545496e02e866f0ce245a47a9520180ba480444f525980ba22ec7e8525780ba1f3c7698d06a4ab01742718b6b0dee1bec79e857905a201ba087c85b021d22261e288bf1111422642b81b32111494e2c984c10a9149260108543054948de3aa8c0ca4630d2c1a489fc9f8f06ac7e3522d8e861c82912c15307f9487e3978afea3ff13cc2fc4dab8ece36aa498c9311255476e07f8082a38306c405f4e1f908e21042d0879d1c3d09ce02e8273009d469615683108717119419e838aa32b03e4041514f94622bd28a4c37b160502be0578144a2870a043bc5141847609ea45bc465116d44fe3fb8b00a27b0b3c1fb5135867a2bd287ac56b0a95364e1c78d92a133460c446503b961e080c570501b80d219fa807cb150f5e2c3a7e3c0b902b93e6e57b8ac915ea3e461cc90f09f03017400b91349ceb1aa473a4d5b8d52356a7aacaff16422e1456a4e758e0e1cc43968aee9ca303ec07681389c8f38fc322863d030615c433f4e3f8b16159c2d84e378896191431e81830aea19fa4a8c607038625446ab4da581960e946d24e338316114270cc05d0032006c00b8a049bef1494293856f09cd36c6026827e9b57013413e4d8185f601f602e807c9a170cf46854c698f5e31a26b4c735238134e61248a309a3f1e7c8a74ac58d922b1266ec76d1f0120463d48e3e901f214c7aa472780ba05fc03747238e4e1c8a33dc80f011a204233bc67700d619ea602c3a323290806015820094b700ac52d4bf9869e28c25cdc03b201d2b1629a922c924b024c4924ac1897e34e255eca4920352ae63559224806b)) (q (ReplayFast.packedGroup 6 0x1b9437985050e8e1d843ac93fca8374e1c14c87930f32151440a53fda7fa506c9c3941d283e15143cc83f10c89507e9c385fb03623e02a0dc45326d14ff62ba8343280e487433f80070922231a9b8cbad086a41ba523cb5915e22d4c5ae8b27160a1e843f58a4687c30fb41f082d4a6834dc49a086e5270e4ff4a0d541d8c6a1e442ce8814a8374dc49a086e5270e1464282938908f1506658b8baf1609505e1b68375068e03a2a0ac39f21d1504e42c8f79068e020a696c8bb1a59502e0da885f0d1a01fc00d82fd0e514f2ea0593cb11194dc638c9370a8231a3400c540f8cfe501ca06c855068a0d1c7c45409a8122cc2a05cbaf16062f3c5805409a2322cbaa03c18d031e0dca9b8d34109c64dc2a02c931264d4dc677185190a0a50143389370a80b15d433f81830bf606c43228479011a3952a01c1f5010950065858bf915f14ffe2ce801aa7fb06d423c4be7852e00643658be6a7f7103c2048af6a7f302fc04153f79f763d9c59353f596aa2d848748af2a7e72c3c49d8b1ea6834d0477193f3036a18d49f18478a7e74d0428285190bf217ec42981b1270e11e29f8c93106dd4d0638c9340a5db0bf497653419dc64d04282866d0bae4dc69f785fb1caa06c49b853ef8bf63f1c32253eda71a22348178a1712f2244c36c8b0f163e2d2453c8ae8a05f4e3481753eb811606b472a8644a7d32d2c5b08b8116b94f9e45d8f32a7cb0c949d54e77a2d239da9a0c45318ae3b8c2258d37003e4d0432253959cb6223450b89130db24d92817ccc9190622348175341830606b40ae517f88620dca771c7191dc64d048bf87111776010402285190bf549763b1875110293b8e38c934124ba1b949c3917f0e22146428293951dc64efe02085fa9dc73b8c00b5397a77e18fa92ed17f268249749cb85190bc24df438c863ea7432d2c9d08b60a7030e84569525d88964e049f18ead0c7a2ad42ce907f00da4972756c44b1d5a190a9f1c2fd1f6a49729f0c4e100dd4e66500911913dd4d068bf934127314f7e5dd93c30c79005600b859519ad004e00a8012a7bb39f442e8611016617fa97ecb1716b22d845ae92fd160938561a38e14a7b72d6c5aa8e9f15e54f66448865b16623cec59953d7866e4bfa9e4c6010bf218642ed5399a79211e40469398a4472c449118ae0a7ab204c04053d396221fbc58a53d19f8e19029e7c93106e54f3658b8b05066e0f629e5cb130f422c529e4c08b1caa4e029e3c33708060f629e2cb2322322c829a0d32302b64d049e1ce55097a021a9e0d03b15e944fe89f8afea77f4df49dec5190bc14eee5ad87f716a94ee61de836ea76f088416a51cb8ea6216c8e553b5802e008a848ca052122271a9d9ca011b66008a9d8c23117454ebe5b3838f164d4eb643788589d5b006c00b8ead09cd4eae45e8844a7532e5c45353a783023f1a9bec0b526f94e9605c85db26fa04e2817cb4d16b640bc5af53a39ec6223a9d0cb5306f62d729cdce11166d4e46035806d089945fe8bf939700324e449cd539f963e106457e539d841e0b529cdd17f273339549a05397836a4e560d6863ea7272314441538d9ec64e345a653918d964e1a9c7c29b03e94e365ad879f16bd4e2e96388669a3f4d949b6938b1a3e2baa9c5c37b22322d5a68fcb51169e347c590495f96622c6c4af8b32a71306c42fd538785fa0bd43c95385a0524e0e5788d39162d4e060da81ad0c814dfe9bd8a31161e2c441bd8b14a6fb05fc0ae537b94622c629bcc33713554dde3588708a6eb2c545928b0303fe2b628bfd17f26e7022c9b8c08d08f14dbe62088a6a6d730945af505f8a32417a9a1c65b165945fe8bf87630e324d0a8b7c3b922dd4d0e8bf93430e5618f42c985450a321d343b3936aa6db2d6c88c8b54a6d7022c00e84530bf6178408080e326d340a49b3cb5922322d4a9b2d363115d436686c8b58a6c72d1c3fb8b44a68745fc3ac9342a6c32d649afcefd16a54d7619488c310894d6e3af9350a2ff114c62b917ea6b30efc95b534d877e0db28bfd17f269a18f42c992c8a6af2d345478ac316aa2bcc583819d866a06729aac6c717c54d368bf875d26994d4e5a88efd16ad4d368bf802109ce112c2b785050ea21c649a64e5b9cb62d1c3588b44a6a309140fa534f96b64d2677e8b54a2ff1a349a4917ea69b245c33d859ea6931bcc3608349011a216431f885f07e207d43b08244a2ff4d0c8bf83f107ca4d0431d853702a64d24037534b95de2d245ae8aad16054d26046808b1cc21dac23b8209268f0c8416a533d8d8e083c99e5345914e227c21688c6a687112c9a0c7190c794cfe1b68373077a03a299ec1f50e2b1c5442c533b96be36cc5ad5337a66e2c1299ccb5f16522d341d38b78a66f2c0c57e8b6716f147268e487ef0fda09944f7533590be17fa999c15303160ff2098c189031a04c40c7801700364cca098c01b002e00fc7c086030262182c4fc533390d221541c6839506de27f2707c15310ba215431f86810d1e17d42f580170b7a383c00b803f0862061c0c5900d0bc204c4504909f13f146268c489c6a66315e43c84f9580de14fc7ca532f86861e4c3e08eb7244b10c4912532d8cda39f2995cb550ca62cea994c34b07fd4c9e10c83b706e94c96193874f04f92ff61a18bfca64745fc72a8642a64319ac837889f0f8a32540c0818b22fe) (ReplayFast.packedGroup 6 0x18f4321944d02de1a047c18e8b003a087c7cc929d10cd0a9e15385050a3226cc9ff923d17da229c4188ead09be28b48b4818b088e41dc162945524d13d5e22f8b089d5b4ffc94d49b3854e237c39589b31d5a15d428c8d370bba4a342828767064a4e144988f571f1e20c42548d23035217ea7c7d385289e41dc041834701fe02fa7abc57512621d3469b928d064a1d9c15388df1eae20c425484a5077247927abc5751a6e4a342ee90771eae151431a8f8f0f26214c82f4f8f92620a4c1618017013a0dd450189b9071a43a27abcfb50f2e3e3c37493ce9d5b26cc153872b1d5a05bc29f844b0ece14647ab88330f1a4e142f080e501ba24c4037939d01053d5e1538ead02de146429f876708961cac2f0938501ca03747ab4ead8ece3ab292fc40f07b93ab6153925f0fd220144018ead190e4e5a92fc2a70e9a141428c929b09be1784a26854526a2497c3c9945590a651462ff80b31f11497e2f0944d0a8a4d44a288293002e027492f89b9140628c49178fa521d14d46365829d0f254a6e273844b00d618f432187911f0602e45f7c8530bfd26ce153872b17de34dc2ee928d0ece14543a689b301124a6c3f494550c721e243c6945728264d4442a8083017e2a1407c83d0a6a30d141079350a8ab512c0418157190e1912a25c6cb052e1e6294dc8c3108a0b0416482cb0f26215c1b993849367230ca2588052536200c00c8a05140e26e44d98a0328aa10241d8845923ed512e83b884505820b2418c82cb0f261e5c42b854506e6512a5f7c76717dd514e0b7853f0112513c31f81b3017e4fdc9ae544f829a055c7abd3f700dd2fbe282851917de3d5c3f4816f08961784643863f02fe3f1c2fd4f5797de0a9c28a85191eae137ca2c85e09eaf0224273806d26b92fbe153874d17de201494d880300323d5c04e85bd0136271c1d88eb897df0a9c3a6851911be517426f85e1272e51343408545289e514c365878f17de512c121806f06320bfaa2ec44b236a18f2a2dcb171b6e2c9aa2cc72b28921a04a2794579462426c58b5455900a497c6ee809aa8a71e4ca27829d28a20a4ca25545180de0a8c06d8084a89f039406e806f20ee281c6ee89b2a89b18f4a1f8642a897005c7ab85bd201a2ab44e354498c7e4e5c39380b527ef41dc04153f5873643a289ad37d06e52fbe03584e70bc2038407280db27ee27bc4dc90e9140520f619a9134854f2fbc9ff943b0a325124273806d0896190c0358f83003a0a9c3a6876711be090c0d7868d27ea227c418883ca8934c8c516943f835e4df27ddc867071a0dd47dd4befa87e1cac28c851b0e9a1d9ca23944909be502c9c28867245e038c1c68bef151204d41a28040a893511c69b84e7089601ac321940b1f063f1c43380b5071a04d2a23d40b288b3e94433544395b6181c59a544188ca2c62a1fc74d0ece38dc9ed940b0e56177426f905f10aa219c1c68fa517de3ee2a1ecb1916aa404c5ad543b8c7a4f6c2255341a6822c3aa1cd363171d50de58c8459165150d63fb8db6a8672c5c593943188b24d9aa17cb1308b22c8aa05cb1708ca4d9a9ffc66b1a6d4fd600b815ca7e72d84579839f27e94f6e31e93970116395241ec83d05fd4e5602f8b30a683115458f4be7a7e622446c38eb491bf237c26b8be6a6734ce43f787ed169d4ce65a887f716ad3b8e1dd836e87c3469c1f04be7a682237c99c93eb097e12f45f38ee30aea131c3b187690ea21cac9ff864708a6502c9c68e5b272a40bc4eb93daa8173c3421a847711424db48d393aca7ff114c037815318ae191246fcbe711be1b943798f4291bf4ffc771857517ce1d8c9a0850509ce4a343a8829928361b2c46f86352591237e3cb82fd24ba167446f8086a7ff2f9c3ae8ee30aea2f9c3b193410c8e131c39584e70bba19ac94687690ea2502c9ff54219cb6285c50c891313ce1b645a38b491f0a2d12a05c343086245fc1b7820f10ea36a29ffd38d07a6114c9ca9356a34f0d0ca104be797ce135c8d3536d85ea0bbc16a51a7a6822f9c99c84d5234d4ce625f84bd0f324e1c5be83f10c8a06d49ff51a79dc6146428a936d17ce12fc25d84bd26824fac99c940b0cf6469c237801b0d1a167a8d3cbad086a469aa05d40b28594fa65a58b590d564fa2a16c85f0bf14db65f384d526d950ae4339429872a2bf29b6cbe7097e12f49a08ee326722eb49b6941f85321e629b6d3390e9a2fb4395845326da50265ac8b5327fb35bc593536d90ca1814a0453398e3238da976c59f00352f9e9fe84e31dc64ff42ba8be70ece177428c9341098e1cac282875525da4a34214866b0c8e114c99c829928361b2c42988570e2e3e2299cd38d272a4db2976c66b251a191c22992ed2672506c429928d283e0bf47da86350bf14ce69c69367266e4e5499c54279cc230643468f8097cf4ff42718be6a84b11dc9f5c1b527d54ede42f885926d30d2c1a48f8897cf4ff45f3876b08a6315c73052ed868610c48bf82c3041e0ff40ac815b010a11da5f3d3fd09c63b8c9fe928d0bba14649a0857508a61cac282874d25da11bc2388429064a50949b4829917ce4edaa12d28d08520d0c8bf916f05860ff431b94238bb617ea976cee30a2a14149fe866b0a32230c976941ea8430d2411053f990ae1b2c9fc541f88ee06c40da85faa2ff0d0c8bf53fd9dc614649a0872b1a6e))) (q (q (ReplayFast.packedGroup 6 0xfdc717917f02b61c9c14c829527850a8e26382a31c7221d444593ff113e229c45c88bb08024e443b4875117ea28c45358a9f161e2b840ce8b10a72321d471c93ff0546229c22291690ad20a9c44f887b0ed24eb4a26949126294d069a0936490eb0a8c3a8887497df28c49e99413161e2b8457a8b090fda444a43ac2a30ec638e4151876926fe21d45f784df05461da471c83bb12622a249c885dd251a0dd410793ed810a021c041918890eb0a8c3b48e3926fe0a8c5f793910bba4a3443a93ed1f0d526e5aa949596be0194594487590aa21d4a4d82cf06dd51261bd8b0ea72314645f785e1272252629f6c68120bd4e465f782a30a321784282885d1ef2514268fcbf915f92fbe5f782a31c721d443b4876326fd2fbe1518e390ea21da43b1851909ce01ac282844b1a6e1cac68f88530c7a190c5f78e091f05347e263806b0896347c1dd82a7272251341b75391880238c49c6943d2672223c50b89d92891347e036806b2722525410f81e50f32396ca1e8d1f27da119473f549d8d0251a271cc75d05452f3e71c8bcea937215443a8370a93351349918e55292f022c9be4e31a8ca0b1471853d1a7a217f2a4ac2a7289a0dcaa49ceb11213242449d549183d22a12a47c9f31045503ea078b2ea917196c5af540f8cb62d52745c37306da0f0407442a78c8605bc74542a38e560a9c37286f305461464a0785050e8e1d843ac948b2911521ea438b52a91719aca45948d9c225002a45c671175a19ac2ba80070886231ca06948b06da0ee407480b30bf61a343478635002e519499e540f854e1d1c1538759281d522ea0693cea81f503ca44cb5316ba521e3f79485971e2c5aa07c2a3281e0a9aa41cb1916aa2d7c88f8b28a81f1bcc39584e30ec240a428c8575281d5206597903d16653ac61188eb0a8ff22449fd8af51a9e2c22a3ed3fb28e22bd2a3dc5eb10b10a8e15382a3113e229c27087591882231aa3ccbf928db36dc57b42a3854e1d64151513596262d6c5918aed220e2b5a02fd3950fee017c5974a57916250bc3fb8a948547295c1519135054d4e9e3d08822a26b1cac3a387612672321c9c285050a321bcc82f88550c7e4e9c89a5449971e488aa09cb1517f22c0a9e9cb1317f22c0284ec0b9008139fe58c865b16152a565888a5d88b22c8252bc2a3011639540b742a3854e1d641538747054517d622f91f6893f03842f042a3854e1b9415182c58a8a2972151c8df054e1b9437982a30ec20b1446084e11cfe141428c8a570d0217d442a85ff1a8a03ec24f80408beb21642fa909d002e519431d80bf26a201bc54a80d3030a0f3c820535185264a6e18b82d4a13b0a74791c9ef140650544dc4a5794ae0a9a73fc08b0112512440a8f23095206a431f449f9a364d42162c2c50a8a127a162c2a709c21cac3b0947b05461bcc3728a570d020b1451893d311590b16162836d06e60f4406f80d500de51b4149940294af1384a3d85050a321bcc372863f20be17ec42a80b900820a7614e9402889b151452b4449a13a2c92151c2a328f20a9a151c2a70e8e0a8a162c855068a0d1ca09808528d90a8e2249391054e1bcc37285190a0a1d84a3d93a705460d1494d42a38d1a1a0442c82a30bea005ca32863b017e062c22688ad058a39fa9d3c63f274e17eaa3dc08b28921a3c31f529b868e4a6aa3cc72b09c61d842708931280228c49c18ae115ea0eac02f5477990e18fa151d403053a0b1415154038f263604a018814a8eb0f5c0cc814694cb2b3c5728a65163551ce1ee83d905c20a32a38c419161151b62de93f59a2a026a93fd27f17054a6e50189b913de4fd45034a9581b24f3a151c085054526ce25284a9078627c2040c081152a34ea153d29b13664ffc15385190a0a51b426f889f26de231aa37c0b3008151b69ff844b17de18f2a35c455163551a64588465162636cc58a543b87a22a1294dc9b327fe50ec34082a71d5a26cc9ff929b13664ffc273844b0a0a01ac28c86431f8e4cd2a33c3b706e151565969455166d51963c882f70f314bae5c78b0e93670a9c97587551366518e3409461915a4e5e9cb87ef27ef270c58a539793862c428c4c0171c32027400c918897df34dc273844b00d601b43218fc71f0600745f792609e570e541ac49b3854e26cc97587552742230471b84df0a0a146446f872b272e19b494685f927de17ec42988550a8a4fdc7c082930f260beca2e808501f63caaa2fd4411849517610481f4a7ef022407f881527ed3cae7c081cd062a219c9c5838d0955073e79581350786073aa24c089102a513a9cbc63d0a8a17849cb9449011220529edc7af249d4bae4d982a70ed6146428293db0d86324442f942d18321a3c7c092eb0f261ca41498894a7b71b0c6488d3709ce112c036879902de0a7493049b3854e4e34263872b13664f6c32385191a6e19b42828755267222b434093ef0a5650f4a10888ca7b74f6c94dc5192535516610a836ca8af0dec5925337a75e4cda9edc7550a32139c035850508964f6aa2acb3306f62cba9edd3ef267b1a04756d11726a526ce15384c70e56146428289b32536191c2ee928d1d5a28c49bd8b0f16262c543558b809d5b1cac9f4876b1d5a217c99a8f8901f65112756c345267a083c756529ba7b64c8ca1f85e09f1f165c72a4ead858a0dca4d9c72b1a6e139c225806b00da) (ReplayFast.packedGroup 6 0x5bc34087630e2a0d2478a83f7053607cc00c85990b3a43047564715a0ae335c3408a012122335c3a291e08e27274c19a8391188d0a763a58714847f017c15189db0e262eec31e863f046e52bc5e8815907d60b3c3b18545054637fc365823f053937fe3b18545010a49743c986e51d2d1c4e4ed805f0546237c9188713086e10d444f806f10de21e42b48cd71f111c4e17889db11be0a8c91887131bfe335c7ce8e978d864fb26ffc71311be0a8c918805f0fd615a42ca863b1d2e112c95885190ea217841f3818b22ba21624edc05f0546237c76688a713b62eec11b8085010e0a6492e89a487e70fcc3cc49db85e2237c1518ecd00be1c4c6ff8cd70c864fb442d86c313b61e626ffc63b07f21d441a593ec8e271d7402f42f18ec6017e02f87130546237c17892311e0e37fc8cd8e9719ae190c042808707d620543cb4f078ece37fc46f82a300be0bc491887eb0e5614547835231922e18ec7074f079e0e3a5c66b8a031de627f274bc8570c763a5a783cf9d0ad24aac7ce863b0d0248c41ff8299053e1e34037842b03164cdca2980149bff017c15188df1bfe3b361a48ecc9bff146415188df1bfe214c42b83f902b63e226ffcf070a0a1464178805f0546237c3408dff0c76112c1fc85e110aa51428cdcf9d0ad220ca4f7c9ef19be008a1f3c34b07ce02148cd4f078eb23c1a918c3e7257d3e7632183eb0f313c1e37282f100be1c4c15188df09c220ce16293ad0c7620cc707c3491e0d20ce1628681295621541ff8299053e383c03742f180be1c4c15187eb11be2eec31e863f046e52bc2a2829905e220cc3b38f9d07ee0d249188a0313de008c1ca8b7a9f3b0a640ac8bbb17a20b3ca0186cb27d920ce17887eb00be0a8c11b82990c7e056431e85450e26237c395876b1f3a0fdc4d291a710660b527cecbbb17a210a416793370d963ea47ce8018a66f426c50142f18546017c11b82990dca1e4c379863d0a8a1c4c99b82d510660bc440a533780be0a8c31e85450c7e056411b82990dca1bcc5dd871317a21d64a01405fa66e1d9c02f535f84720bfa02fc05f054652ec38987eb0e56229c340842d21364d8294ecaeb0fee2bb202fd3370ece4a743f582a32976415c0b7871329660d2446f872b00be0fdc78a8a6103e61a349c7405f8d02131c200805f226344c484d8b591b462d8202fd0570c86054c340801d0852089403784df01da017c9af93b2a9774cdc38982a329660d2494e83d30fd6237c263872b29721d9c14a83f7080210d421494b5a6ca4d5c6d193b2a66f0a8c46f87eb0e264a74a59933d06921caca5c829507ee10d421493a1266e219a94ec7592969017e3408349253a017c45654b5854652cc3898761296952e631e863f0ad2054c03754b788be2c8aa5ac6e50de6138499e83490c7a18fc72a8153011a01bc12294a8a9671c4c15193df0d02415c38accd713de3bf450047138546237c38a8c9123721d343898349054200640ac83fea95f0a8c11b8435114d1c4e3aa87150e8e0a8c36187eb11be1464a578681296621543898dff0f2615a4225863b053201bc2f0818b07f152ce34094aba95652c61a58858a95752ac01154af9776280c4fe8023137252b61d58ceea957472445647158e9a1c529d9cb591de62c0238ac2a311be4ecc991815b27221b1c1a4932302a6137c037829507ee0b3c38a94a8a7671d1c15187eb09ce112c036875519ae05bc31e82250d024ecc3468349047f1b1c9c7823f003152a614a81f4a94f21541a493d4a94b0cd46b44bdd8f422f7479d54a384ba0bfa9eac085010e020c9ea549f88be2c82a45d48b166552464f18778a313106479d4f0785420ffa3f5c2a311be0d0c3f591890aea177494684311e0e45fa9b2cb1f08be4d928c4c5192311523e1a1842722dd51ee58f87a5164546263f582a311be46243a688df05461fac2f080dd01ca0d0c26f843100de0fdc14c8295272328049ef8dcd004546262f080dd01ca0d0c26f843100de0fdc14c829514024f7c4f7902f8d023bf23f5c2a311be1fac2ba8d3708621d743ac8e2f02b64e423f5c5190fd521d6a3d863c8fd70a8c46f887519ae3f3c263872b2922139c03591890ec61da43a893ed122e523c20084271cb64e3481786d9176e332450c89f327462bcc5aa8b5f16b62ca43f58dc4a91f0d0c1fb81e51d154d2632d8b30a05f396c9c68b45169a2d245748b1f168e4d0c3f5830f205e523a8c4d49109ce01b403585050546237c43a8cd71f9e0d0c8c4874d0eaa2304a4f816f2692109c1fb829b0656129425483b903994d26198942d0d1a4d22a4fca031412271c01193958c0a327a9a4c3430d8e006411f829b05fe1c4c42c5189a9220a8c7e788df10ea335c1a184c70e5646243b3949f122e18f40b786810d1a006414d83f70802109c89893952692368e6d18cdca72b2d645918aed07624e52a4fca031c2228228c4d49105463f3c46f887519ae0d0c395876b27da245c9c6867b0c7a05bc340868d2676462414d823905fe0fdc180831b08024ce4a4f8c56a9432cbc58d8d6f1661527e76b9278a9231d74a48538fa71e0062a48c7592921283e1a18427228a283aa48c2a311be21d466b9390a7ff245c04393ad8f22519440a53918de60d0c3b084e1086245fc1fb8e2f0e4e0a545018bf5937247340114875868615a422584310de6)) (q (ReplayFast.packedGroup 6 0x2f760ad8bbb22b60fe4322928d031e15ac33f4a998d821afc5fa43058eb2291c151830502b21bf453086e506920ffa523d3391ab90c169c2872b05461d64523821d06920754530933907a60fdc2009367157e2d4c5788b5d16c22d6479d87a10d62285c76b8bdd13b20c2c182828b07d63ab445789411531479e94685e523ce177a9b3c72b2051291e530867b00da0b24108902916c2291c9b38ff702b6280c276938f84860bfc00d44ed89da021a9c2c2a30df94d9e22993668dcb2984372821ca59b0ee4966535b83624d6a2dec0170b794d6e0c680bea36f20148db4f27a70e3c9a89ed13d04394d5e2a288030f213ad62378eb4a66f1ffc47b52eda2b64a32189c8f712920c4a95fc541003549760ad83f8a03701b480d507f8c8a15ac2188bd19c5e0ff417a82a491bf0b3c22846e5859e0fea273c6bf0d8201021f5cb5318562d6218ac3bb15090bc600d81590c890a8e02f82f10a0a1464a16405f80be0bc482f405f85461b94225805f05e24afc33885190a0a4fbc15186e50896017c2ba84e705e24afc3228bad0a2a41fc28288df086a507c0ac83eb0ed619ec2cf801b062a2f421f5c2a30dca112c02f857509ce0bc495f864502b22eb421a85150a0a237c3b383eb114106765458abf16a62bc40ce8b4a87d720c492e83eaa0bf217482f52bf85461b941788e36a4272c9c20c8b049c73217430047eb96262c446b78b088dcb1b9426b8e388dcb1d74178805f0aea237c372806f02a6063c90983f906920d2c32293c30a8e14647c446e58eb21b94178805f11be141428a84d702fa19ec3f5859f0c7247823f5c8df00be1b943ac84d702fa1fac178857511c61d8426b85190e56417c8fa8855052a4ce41fb92b121364aa66ff88aea46308c457251319602353c59142a385460bc428292c887cf45fc1a182c322610a8e02f866b251a175c17888df2462138c282876b0a2a135415183e70cf647840ad863902b217e42fd93ed0b3e214c42a8f81052a08e4a2e43e78cd64a340be88570d96456c0ad93ec82fb507c14c86390a8a05f48ad83e707f548c626a9230a53f2ca45aa8d6f16b54a6e3d28b1ea4bb0a44976523185e2017c2eb857509c614142fc885510a619ac94688df098e1cac15187eb0ece0f4c909815b0c7247d4a0f829507ee100495894b4a3eb01149df51e18c8a05f48ad834b2785347695882991d9a08844f7c32525620b52178c2f100be18d434085751a3a1a344f7875d0ea241fc9d68eac9fef4ac41fd4d29917634a27ddc4a910f6128a68ec76305e3347446f805f0c6e3eec5d682f122ba2f347fb949ca0830bdc1798fc2979b10d45e64ff780be3eec5d68d1d05e218dc46f8681098e1cac26b874d0ece3fdc5f68a569fef222c1e984351c5e2fb484d936515162afc5a98af1033a2c127ddc9ef1a3a0bc402f86810c8e131c3958fbb09ae3fdc70893e89f77017c2ba89ef0cfe063c0c4818d00d2347417880210c6e1a0446f872b23c21d343b3821f23ea41047dd51f59c5e40a49b051e189ae0bc28d3cb7f247534761788d1d16f927be26a82f180be237c15185750c6e484c34091a709ce0bc43ac874706960d244f751a78aea18dc9098519251a05f48ad834b1f1105f61a4829507fd017e02f84bd02fa18f28cdc3bb06d94576346868f00353e0e2ce8812972f0d0c42c417d80be12f425f81f302fa2e5c7c1509187ee0bac2524f838d021d447564eb5863e12a25cbc76302fb017c25e817d0c790b165ad8b2315ae2c0475a942f11f105f602f84bd003e0b140be864302de4ea20bec05f097a0b1425f81f3293a237c02f82c5097a12fc0f984d70c86007c7c1817d00d205bc5cb944d00421cac820874d0ece087c7ddcfbb2865410639590410e9a1d9c9c283b9288d295e52b88ac858b017c26982c4a0c7117c57b487995f2080c57242c580be12f43218153058a4aa445343eba12247d2162c05f097a12fc0f9864302a605bc162887909a6418c346801b11be01bc148875507d60d0c898c43107ed4336269806ea123469c1fb43eb804208841f550638de6136c1f5806e9e2b418c5ac43eb8d023c1c1f58e9788523a5a783c8b1047e36cc93c4e9785224a6a43cc2c500be12f425f81f326790b1602f84bd097e07cc0b78643058a1d3443c4dff88be2c9a623cca1163d21e60a9887913b6134c95849db8d020a7243cc8df13b60d0c1fb84d310f201ba4edc76713b52f4614894a305a9276e26b80210442134c03791f510f30a441f5c68d00350b163a682c486330e6c1cf8ae2858b017c25e864302de054c46f82c50686134c037843107ee0a4416083eb00350b1602f84bd0c8605bc25f81f309ae054c34084c70e561454269876700de0b14010822110f2006c148831905a921e62ce90cd0e2b426ca0443eb8b1e167442242c588024ac4898429d916222b4a4f87f7047f328459141f382de0b14a32801a80bf017c15183d30fd6131c395823f03e6100414e863d0c7e4f7ca5c8bd10a5639541f59355086a0b3c3b1808d0e2a4e343b4935728424e8a38ac6e526b50a760f9823f00be0a8c340905719ae190c1f4829d113e21bc43c88b91f124d5475642f18dca216214ec2a300be07cc11f90570c860fa414e93550d020bc4756429da0ae1a0414e871483e708fc02f82a311be229c0f993df29720d2494f41f3a0ae) (ReplayFast.packedGroup 6 0xa8c354872b0cb61a1434394d529263474a658d5d157e2a2c52a87e90ffe2e0c467816500de19fc83b8bbb1405524e3db946d28672dfc6c751af95622dfc8d74d1da9262c5a115c0670e5608aca198d1d15d2534c3e18eb7277a535aa69c0671a3a2ba439594d329af405c57e539d852e4e72a6ac6c90a8e4e8aa69c72b00ce3474a1982a3261a53467b088649a3b08aca1994c31a3a1f0c75b93bd14624a3439594d10e2a426aa68caf5155a2b8238ac1530e294ef69468a4701ca4ef21f0c8ad0fd2530c1f08bb0a99f182c54954cd8c162b32a65c343086252d2a61c7c10a7e16bc26f86690af5347615194330e56219c814930d1f490f86958928d2986347419283e0a993024c04a848aa98f10c41a18bb129874a3414c94c30f2d5316a4f88b08afb15f438354c38c720ff2a60c7bf0a7e16bc337857aa97f45a445354bd9c222a9a4cdc99b0b4d440e3329102a9771814553535da6ba21141758796a96b0fe41fb8153295550ce39594331c222b9253ac6c914e930a634286871706233c330841d112108be11787ff185152ce2b286d8a95f08c412954ab853201baa51c03d00761c2aa46cbad046d511e3ff8f0a914b14fc2bd430986122292746c4211d19359632f8d649bf71cac2638dfb00bd3e8616191c29bb73e846ed422ba88e1cac9218aec801b003411584eb0e1551b626787b70db1511ea23943315d5517682681c10d49514e2c191d4a88f1cac3fb944728a622b4a2e8bed1ade2b8aa2ec6810fee2bcc4338ed713ae358c1bb9118a8a70e7c75c44b98b0a12e4275544780ce2ba4a19c72b2485508620b8486a82b080c91d4ed793c6320c6c38ed717c14efe2778044a71f2c443fb8b12a4bb14fc9b746f181ba1792276d3bf2841019e27686f10eb2019c92e86bd0f8a1bf49c78b5316ba1fbc3b08b1728b650cc518538f8ec21bc4276925d0f8a1af437e875900ce1cac9c79415286710f4a10c21b175a3d02a0ac7c50d7a29843cc853f26de19aca46538fa71e426c9dfc2cf0f8a1af410991690a7e49829d9c06b26dd4ea610d8bad114d4e66a368af4a4bb019c92e940aa71f231c8375371a6721faa92ec75900ce1d8492e5367971e2c523f5cb8f0fd5019e2768067192a19c40a987590f8a4ce4a3b535b8cca198c4754f238c8a060c8a844ed9e462d4c3ac8b5d0fde13b4a424f2389da1d643b08f230e56219c5c7839f26b61fbc575535b95de50545a8525da0fe3c8a2bfc57f0b0a27d44ec8c2aa0ff4ce45c74f23962a47345704e258c02143c2fe4d01872a2be2523c0e5277d283e207833707ad21d61cf8ae08de31bbc02f44ed80ce1bc427687c722a221d40a983430862501c76c83fc90eb019c276915102a605943e387590f3a1cac3b0936714aa2a2c55f8b5316ba2d8457887ef25521c54323888d115a286434389f71c4a41d238ad2b10c861e1c2a383fd089a0d2479146e3916222b493c87ef293d13b638a875900ce1bc437786e30ec2291c1a184ed0fc601ac2b6857919ae21d450744ed884e0d0c16389fd089a114c238846f048a52a49cc84ed0035291e52387e30ada15e431e8bf58d023c1a523c343085e0b1c52383f690eb21d42ef4717a67222ba38ac75900ce1bbc371872b0e2a1d8438b4a998d02445a4fec429058e0fda38bc67b148e1c5c3f1856d0af220ce99e863c8e2f01b421482cd058e11341fb8ff706920564276824320520bfc2de47158ec21cac38a417da51a18fa098c54b19ad019e151806702621af437e83050e2e20cc942817d175a3d0421b806f0a7e335c9ff417d8d7a0b3ca0d817d1e8120ce35e875b106229843c94717a6e2227a098c76102621d640339345175a10d499c8d5d10ae497454c41318ec21c5c03382a30dfa0c143ac867b14c24d145d682cf042241bc22688c70262280a38bc76100ce0a8c37e87590e2e08445d693448e2f1bf41828a610cf60874167906f089a231c5fa813194c20874167844d09da04c4238846f003518ee1a483ff05fe056400c444d86961c5a182cfcf04362eb2098c21d059229843728159271d019e1518759060a1af431d8067026211344199387036a16f231dc6bd0692245c150907f0a7e15143c9821100de20540a993871c1d04c6942935b1405019e18286bd0eb20a8c03383430dfa086c10981310d0211349d6853f0c7610c46528e2e82631af4942935b197e08dc9ff808701060214946853f026219fa033c3050d7a1d64033844d275a18d42a38833270e06d404e8015003234040114833889a4eb42a386350a7e20ca033c7590e56219c18286bd05464a149ad806713fa083481449fd93fa0eac3b089b8a6b70d2c0ad8bdd17761914a0d93870a7e1514037935b002d4a162a384c50f22166c9d6507f922e0a840fa85450f260bec40a43058eb20c1483f933d06864ce43b088af08a62f7454c507f8eb24cf418282a30dfa084c10d87590e564ea45ae8b6116b21e845b093b314064a149d98a030686191c83f8639111a131450b940389d24fa64ec83eaa7534ce46ae93a8a77f4a342f253b38686056c83f8bbaa7530864109834317ba086c9d4863f0c7a054c037853b17e94ea61a18bdd0e5641fc31c88650c0647d49d1c4ef09890c163b08304a50b18fc31e81530a7601ba76bc6470a5618f2182c759148e0c1442b8a99267a2f7254cca992509)))) (q (q (q (ReplayFast.packedGroup 6 0x38447b0916f16594e5e3058adc9de7182c56a4e6380ce00349d08e0d1cc64e5c3958ef316aa2c1c1ca8eb89de70dec7798afea72f2c0c98cc72b1de5398e3959319272e4e6c8b78e6319be2d52731c37b1cc54e6e9cb8cdf29b545be30b930d22de1354a06539796a24e6c39588ad1c222ccca479396a6331cac98c94c329ca398e7318ad4a9cb1cac1bd8e6315b9530e5a8939b9bbe2b6298cc6810c2e39ac8b794db0e564c641bd939aa6331caca618b50a2df4c34989931922dd4be611c92f8a9c7283413a54e1872a2c0aa6fc3a115b1525615081f49c1b003403393a10e56383468a8b1e9c1b1cac7068d1516413836a4a837b1c1a2c92a6ec3a710cd53669d094d929b72d445a29395165d5366a6c8b491be62cb2a6cc72b29873844a6154d799be2d7aa69cb6710cd531e0c2818706dd39ae42a8e6b2819517ea2f8b5ea9872ccc1bd8b36a98302a406854a9917a22a425681cb19e950ce2748cea8b4f1f042d35431869252a2a05c34907f941c60da9070a7fb0cd4354820307223a7c9ded04713ad4d8617a83f8a6bb0cdc47f533793ba25941c4530385220fda972c9e1139110fe3eb843f1151411e6648cd1208e2682912c01d01d147061db821504e900363b3800c9bab3754a58517d975a18d431b914b886a0a64a0f885707f9033e0e180cea0ef4ac4a5a504583fa51ca812c81116fe3082732c0d7260536262ea85cd019a36220cec7c30339385e3428687220a45f44759337115d362e14c844d1062280a68ec42f042a0d0c1b64bdd984223aa41cc0210d924b92418c209052e0b5238ac6c90a8e29a22e5cb1112762c822d3c53f122d128629f818d00dd0f861a58bdd2382005a1edc22b0a7e1e6215ac1530c8908ae1a1922500dd07eea4f88ae833b10bc1918299042a0b52006c00d033a1f5c5d687bf107208ac90181fa801b08ac15a940b04560ad4033819d16962d4c3e18eb70f823e640b28b1715e200349de8a30801b1a0458b8b610d522afc5458a550e562cd4342868729260a347ef800c856b08ac5b0806715e22d2c39583e104562d840ce879d15e2019c5a58b5310321f0c75b87c1056a4a349de8b050e2a340c1ed8b26856b019c5a98b4b15e22d8415a81650f3a1aa455f8a8b14aa1cac59a8d8f0cb6524c1468a171436233c4ec89c1133a08bc4b885a68327064c35042b582a605943ce86a9157e2a2c52a872b0d0205f459a86850d0e363ca49828d142e233c4ec822f170509161d78d8a83f72c5ca188bed164d06760fd8bed04562d4c0ce93fd16b106760fd82a30456019c5a994c1048a06743358c85114e2c9c2f2818b1bba01bc21a8b16833b07ec5f6822b00ce2d4c0fd8245164e536411581fb00ce0a8ca6084a1160a0f4c5a982451116206457890251696080c5938b3516a62afc52a8dff033a08c419a8c6722e6133c3fe895d12c633444e0835b056a172c2e48e64894345a4a5f88a1175a20c414c9077173e535a122c2a3048a19ac5d8424596962cd45f6868105465354343868515e22afc545872b164e091458b86a904623ac4633833d12ba25843ff89a1179223ec2da8ceb131a13aa122d48d086a0a642268a031d9a0d2483b83fd02b2317a0fdc2a304562bc40338b4b16a62d8412281fb16b21cac5d886471b0e285c4ec8e9e87c34d843408b5316b21fdc76b89d71d3d07ee59a806716962d84578872b14aa2a2c55f8b5316b200c63d286a91d3e275c6648c8300623374a368d87099a19940fd43db96fe2e2a122c22b048a4e0c2508067045609145788b4b160a080c68e83db05460f82250c0670456091470b43dba9862c145b082a315e21a045188b1709420e441ed92b126ba3b34a1943db960a484c1ed4d1d8456091403382a316a634748a58a31162e32948229433a9aa280c954c15b06962f7464c83ff24ff1a3c14f80169f531b2c1a48fa88b4f2e0c2d381950d41452e033822b1c2f2bc470b8b4a9a3b2cd45b082a316961aa4578872b0d0228c4a49828d0d0a1a1c58b94d5094234749ae8ddb1406411648b8ecd0a7e4ac26edc34b17b934765828203157e2a2c52a8b272426409468e8ddb1226254c822835e9c2f2c141018b61242640941ed4ddba35e080c3548d1d12a627648a5892106be08bc266833b019a49fa68eca17057211846ed43db964e2afc5458a551bfe385c4a982b8848b08ac15183db1a3a2c5c4e186810c1e53545d8940d0bc64a3406e91f50d960a5c107907703ea20141224d1da986532c22988b12986531ca6d84138fd24aa21edc22b00ce0a8c5a58b531a3a534c58b89c304562d4c0338b4b15e22d8459a86a91a3a0a3415194d3162e1caca498abf1516295434086850d0e1194006806b0a7e19147e38e2510a642e43c8400d8d5233945c188fb131a0032146cab10f7250ca006c9410eda233c0b29105082619fc50b8a110c7e27644b3813b001a0a341ed54d38686109ca6d8ca529962e441fb853f29a6056414f86c926ae006aa6dc68129aa12849ae94cb172214fca69535d88de11c42de44a1900616b427984a09a3b2bc45938d1d26ba53666ee8b16a6bb3294a65806d0a7e16bc68d88c326b9535e2268a029a3b2d8415186811a3a14fc2d7857b0c8e5354322813b29a62c5c22c8409127636dc50887e912ce1e5c14083daa9a7245c0ad8a029a3b1a045b091af166a) (ReplayFast.packedGroup 6 0x1dac3958d55011e0fae7e58efd0f3e1fbc55f8a8b14aa1a0431e852b157227944f18913134e27644f98bf3102233a4457882103fa0b948598aa0811f2d645a986470cd619bc5d68b3518820c8406586071dfa2d643cf8b530d522afc52a86850d0e023c1f586db13922fdc5e38ce887d716d45ac8b530fde2a2c52a81f703fa0b54858828113162fa427593e913c9023e5ac879f16a61fbc3548abf151629544e785cf099a268c5fb88ff115e0fac67483390676023a16cc1c3074a1fbc55f8a8b0c8e19ac59a80cb0c0e2fac48889bd13ae27cc6d281130d3e33a44118a43033e012c16c8c1a97d7181c1d28cc9186a33445f58bf31aae414c52d884f1449142e77b8b53001a2d7402f8adb00162c14706872b0a162e4c3e686711b163f2e59a87ef2721362e3ce87ef0d52362c58b8fcb0b6a16dc45686810e222afc5458a550d021a14343863d0c7e15140a681510b7a280c16b81d5170d3f2e19b88ad1f9623fc4f989a310421a546ab4d8b990e08da452cb930ce2147647388a28a1700346c58d551c1a4d149d982a31c1a00349448c410a7e229471886430a16147442992989aab003477b8b5d16a638344638b2729b6539c6aa4d8b9dee0a8c5a9800d16ba1fbc70680670ed6500c6c59484a807003477b8b5d16a638344638b270e0e35529c8c8ad0d0218fc3079390a00b178480285dea7233f742f050059fba4c8a77bc72b00be40140058aff1dee2b529a8c6590ba94c6671f85b10b221e42802c05f00161cac6ce8867072a3ace3058ac898130a6422647078cde4aac450405f9c1a019c006876b009a40141e1805f16a62d743f78eb316b23ab434086170e0e44645c78453162e10b498c863d0a5638fc55c89e5122627646045319975a225c19084a48e0f1c1c151800d00be2d747598b5916a61fbc033876b009a1cac30b8efd0d0218f42958e3f15721484a0189e48e0f003402f8b5d1d662d645a980670ed6383480283c30cde2eb4620832105461e7c026872b0c2e1c1c0fb82d504ea479e17981eb048d3dee0cc88b49b1710b45d683211b161b249424eb380ce00343b58e0d200a0f0c02686171d66019c006861700be2d4c3b58e0d200a0f0c02682a31ef653545ae87ef0cde2eb462083211b16521202fc00b00be4c6457f4eb38f962e4c3388eb29ef7229c2168c41088214fc321944d1f8e04d202fc067001a1dac706900500be479c9c886a90786013439594091c224d445d884df1bf61f844e4832105a22fdc7bd539180be019c006876b1c1a4014151872b28122ec49c854098e5619ac9c8ce1126a31fbc12f8b8f1615479e30b800d1c1a40148f3842d1882110402e866f0a7e0a8c2bd850b0b524eb4429864325333f1c2ff51e780ce00343b58e0d200a0f0c02691e725321f2c5c98eb3839604e409b80e102fe32642d886430c7e112c7595299a3ce4a264538e0ca3cf3834335800b0e56367443386051a0146860ad808680bf185c00680670ed6383480291a116ae1cac7088b330cd64a642f085df01c2137c26a949927220d2488c805f00de114c4fe51a1878646842168c4100ba19bc29f82a30af6147444f944d093a25628d0c6170786013439591a1114e2e4c0e5813901c209c28d0c72b0cd609c2802d00526a25022802c00b0e56468400688c729d61cac033800b26a2530c70694dd113a0b4c764844700de2f4c2bb8cd7200a479c94454dd801a231c005935129863834a74889ea00b5374a749004a9d700349a8933903f60034706800b26a2231ca6188a329d31cac33594dd25134a247088b1aa9bb1cac7088af8a6a33834006935116a62d7459394dd118e355447394e69aab1fbc6aa54e7a5565396337889ea9bb003470688c729b62e4c33888a2a9b72284706535180161caca6951a19642537457f428399560a0a762c53f2555382634086e298131cac35487ef1bf630224eacb8f1067319c58447078d521fbc5f989c919922fdc4f9870713aa20823f5cb93114d09c67088b3280173834033800d0ed609c45a98b5d0fde002c3f5843d076e3b144538e091d9220cc62c94849c1310f445387cd17261f2c76c9484801709c40068e0d00ce1dac02687eb087a002c9a888a71d9220cc8a2907f162d20ce10a806f0ada20ca6aacdb7162d09c67068067001a1dac3f5843d2342505c76288a71d920edc1388c5906da0dd41a382a7068a03a49e18bb084e31cac1388d551c11505e21e804d26a2229c764804d076e185c9898e09228a0db4153940d1c7e112c26085209c130854105806f0ae615dc2b685210c8618f427785f11c123e229a8c3b7087a2eb410a832123820db41a2824705f20bcc252889705a9468670687eb00ce00343b5872b00163b141db91a124b710f41b68375068a496a8d0cec5076e082c432860324b6348442a940d1cd613bc34791a0a4b710f445387cb17261f3476c80d9289a151c4164ed982a63b641154ec5876e10f43358bad0ce20854a0b400b876e10f40268ec5114e2e4c06f81cb00153b1692d843d175a225c10a832123824d4441882468fd7383400688c724b64ce43f58c871d891fae92d93390cde2eb48b488a1058e1c5c3f58453244d530e5a88b251ade2d5a92dd25b24014e6e10a806e9ccb056c1a58e649cc749c49464e0d80ce398c00693a10e5650ac0338e631c1a00349d0872b10ca)) (q (ReplayFast.packedGroup 6 0x2a866f382b893570e3c1c98acc8e172c6ca359438806b2c445978b2115fe00d456a450b8a1645ac38585cb0e16526c38594491356347c1e4878906f64ed24d5c38d077e0f0499b8aa08e170eec1e2937e8a1738048b5850b0b9721741c68b55281e2a542e58c01190618641e0883d1ff5142e8b58e010a1626ac58c8b37169a2ca4a1b870b160e4dec81dc1ff07922b72385c6a9163221741df8af30e623ac41188961179218fc38584e9279126ae8b58e010a1652144d5865b28fe285c6f3885d071a18542fe80f120763a3c57a548590ba0f0431f86150bb617f299bc65b266e24ec50b8a1d1bce23848788eb1158d4cde232865b163e28e45518a6f159a2b8c3548607051a1cc411894931f6e25744b18c8313824414a4252ff95422c2a6c9c2b91bce364a944c3a501960de61bc82b89c2f0e3c7fd49ab961628f45538a73165a2c6c57c833708b218fc09d89ab25fe24a43db87b9143a385c6ee516b806230ca700c031117e38027aac0b502fe03a2285ce03117e142c018864716aa172c50b89a710ba2cbc8b593411eaa18648e1c3c9110945ae42e86470c2a22141c683c11801142e42e8e03117e191c01886150bfa17e444280f109d2142c5878b0922d640ec57a516b871a0efc570873108be08c499b8cea8a1721740188615110a0e3470188bf0c8e188c8b58a31296640ec1e492890a1545ae42e80310c2a22141c685fd01e217e480d8e03117e49cc32383bf242239ac2778d3722d620ec41a85710cfe0634a0391d9238607a43c9943d17ce285c6f38e8e978b0ccc4278bc506dd00d619b8034a0770e3431194b329a22c64584947f0832285c4d38953170a2b2c1e4883d20760d5aa68d4b3071a28c41e493b50d52142aa59cb0b28020f24a5953fba8fe43766788b8498032c445aa8b21152a2b542e58a3321b9142e232850b15ba2ca40ff8b068a17119441e947f27f6285c5088a1d12a624844b388e10b6e44647a288af07ae0f647cd850b0ffe0abc7a58c00a9672cdc5678b1b15f251fc51990f295432cdca358ae5159e2c6c5508cb5220d50e61cc90dca6eb1cc49fe51e98af215c44244fd188760634047403180161d740184e25a0de50248b4403180161da40184789966649e49ba4031801621743c480310ec6389430a85870bf213042c98fd114622c249a0806528253f4669488bb1fa247a29dacb1f161e2bf45968ad308b207fa9a0ca31162141fe89085cc8f13002c3b4800b00621e2442e8e250c2a161c2fc84c10b26152c035866f1f8e18fa121c2d124e20db405b80e8806300c41218aff00622c44005876917f1090e0188b1129a241fc005875d29a2002c3b482428063002c3ae8030a5db1d7c5fc505f8546177a018c00b0ed253440188d1fa8264deca24837b1a3d3dde17c82469ceb1fbc5a44b5796322cdc56e8b29160e50dc0ff486f8af21f9a018c00b0eba00c20aec6c11eed00c600587690062002ca68861b0f121f7415182d9261a177c334928d16ae0eec498815d10aa21bc1b682c9094a12b40d381cc96af4d0499c949b06f64d9a0aec0310016534430d87890fba0a8c2f180dd0bbe19a4986804f05b2220c46289311eda4fb40ae85b109de14823c4d4d104850cc600c93b48063002c3ae800b0ed200c45a694d116be1fbc58c800b10ba2bcc30a8e250bf203c42748e7513ba2594a59403180165344a2480310ed2534412194388063002c3b494d104861cac1bd8b5714a22a1c55d8b3300622bba121c00b10ba18542fc84ef09e639ac712905f1ef221642c392ed048651bc3c4878f062a11cc17f833129b70b241658372a893512458a54d18ec6002aa61c1e3008552ce118838aa90b385c8774b7f9b222dfc7be542b88ca2c2aa0bc7f7166150263ec94e4a8070e4458245878c7a161c32253e98fb6084437e53b384361bf29c8c5970a954d265a88b251d622bba2a0c39b16450576045801f0a8205743225331830201ba976ce2525da03fc7c04c019802051a976d4d50082389294cc56129654a2657e86a915fd3a6605c8e990c8a49762b5863ea463406c31f4f238e22406c41cc5470e223c8c41c50e190ae1b9c1b64f858d623e12534c54514d142ce0d381b1026d3f2e1db820b06e93bde1db93f09d4314fc9984e0d8642128a6c5c5790c7935567588b5298371af49ab4beb8ad61912550cb0b24623eda527ceb726ad291e2048c8312d22f641eb879d21c1273e31b92ec93674d245ad498b97ce39fc9a193490f4a2f646c88b1a92230f0c25541f38d92151c0f9450b97fe3e6a1f5c15b1d42113216cc069148d023e42a836e80cf03ec020405f81c2293a006d44d0bc9002e033872b00162d2ca68872b00ce002c5a5800d0ed63834047805f282e50aa02fc06700162d14047805f168d023e0058067001a38345a28b490fde023c3e688ad0d025234975408f80ce00343b58e0d00162d245a287ef011e0b640478b4516921fbc456868124ba18f216cc66f175a31043e6832110620a8ca6a89c718124baa047cb4516921fbc4638b1f1b6e2c3c45287072689017e6b78b1e80171cac033800d0ed6383477b8b5d00162c1402f8adb0a16023c16c8b5907d62d4a16ccb590f3e2d4c3f7824905b22c9c5d682c7059a225c44e88af08a626cc1fd9484811f003477b8b5d0a162d6402f8adb00162c145a98e0d00ce) (ReplayFast.packedGroup 6 0x21bc34781d1020217fc25d86f7192a226444b920e90df17e42fe84c10bb61912383c85d0e0e0d0c7bc8cbf10b23dcc60493ed2552056c5eb8c990d1e005c62f829f089a10c4217853f10de1e5a383c8d30e0e222c71886c90d964fb470483eb10362eea7aec2cf044938c638388d311162174718923f10ba52c49f64e31911638c49f28e090e211c1ea4d885d0e0e4ffc38388571eba056ca0d8c9907fa49fc1f54f5d8d961b2442e8f5d140e472463354e78c2a22963b4887e8e0f2294383541b91364aac29f8cd6a7ff216430a917c9df70f2430c8efaa2fb0d241a58f890a8e45f45c9889722c945f60f9917d1c39234e9ff88c510ba234c42e86150b854ffe9ff86bd0f8a4aaca0d88a6a8a7514ca0f54e589b61bda7f6cfed112153768908d56a8cb4b3c44e541d8a8a190a9abc3c700ad4cbe31e864502a619fa942c219269925fe22f8f4719422e0c61488cf143a070420e897e81eb269c49085cd06820cfc07a45a786861b2c1509285265e200c00c815907fa169c2184bd782b60fac5eb8644802b056c23b8017002a0fe46d89356a50b201414f932e9db33e8410f82cf089930261a184331db230245f8808529b93b665d68fcf0f963b62750cea100dd2f5e29f843090df1f9c4378bd69c63151c718928528ca507471b54dd810611daa68c06b00d21f8aa59c06904362eaaa53c43100de054c5e854998fa23b4aa12c7d109c23a8a9ffc6bd0f8e14fca3293ad1c625074562864502b64ffa712c75f077e49ea658c343086248741b7821b01be01ba5dec75d196108ae3e3822a860b0d0c712843328ba2ef444b866f0ce22eb41828e8b243a056c226887b19460a44a1286fe977b10cc7e78c950fb21f6c0a9822b1946456414d8bbd08ed517635e87c5060a515e37e82a30df1506e5d68299283e506ca29c63907f550f68ad82a4a8131d5c2aa4829866a2482351d06f28124aaa23fc3c914d90c360df869e860f26fc4fa8829060e11fc343868517065174186447f93ea26fc35188b508fe20a2a1ac9a711b6254c20a47078e0e227a8a4caff15fa4524583542b8c42470e3b491c2a7f3151c17853e98a8e1e6a9f2d01b10dd480e45c92030cde19c49558cf51141335645888ad08a61fa47d44a4f8ec6335215ac545056a293a9e4c08902b218fc322856b1036406c33f83fd031a0f849e2854b00420a929e2c5470542020a9dad457163d4ec610c921b275f09fc13d82ed048d155635e8554a74b46d401a53999c1200d26e7d31115c531261df8c48978b30d464189a11b9e2f12517c3c70c4228ba9aec5730b6133de190821718f92fce2d78cf68f631ec41028bf2a513106494448ed8ff623b290ad1012429073e02681ce82c700740b1532186964d7244ec89d1e19495e3ac92569f7b10ec7de514b8f9a452a988c73527614a8636493f8a1df0ef498848d99b62236269ed3211a793f567ea90ee882b0e9420a5075a21e41d273bd2ab1ced3b6676c806e87c3056c1f041cf8c3a073a0b1d2a102c50c4e04a8312a6bb215ca53509188de42425e8c34317a14b460d593a4913b2274968528380da4a0a7dec0691f7945661a19158a6b30d3c69c422f8e6208ba4f7c06d13dd0f9e03683e6a6831774a4c52ff90ba4f226d2c6071b49499e010926692eb0cdc4ba4ff39a7a3fca8e0c32123814b663eb93e4a4bf0cdc92f4015802a2eea924c34526b1236616988d8a46f217c91b4f978d963e5a8eac47b276910fe45e843ea3a71b049f4514f8cd6177a853c55728a540ee1a793ae9fb70d1496c4f43811a4922794c55723a93c8e25e8f289b630b4c7ed4c7d878636c260dc093012a12322e5c7c5214d161e2308c7c8a171ef460d4273814a51ca01ac031006a142c2e582731d62217430a85fd110a161c9088e3f089614a2139c031006a142c2e5885d24b218542fe85f9110a21fc2c384ef1c7e3c8c2259081023e0f2c2ed827304de18fc5d6889b112e20c416a91f50f1e02ec42c4f2390ba1af43e28f4310b202ec0f3834c9d631af43e284ed0df131ae44c8f5f22d130062b687e08b973ac401a88bb26e2142e7028034858b313c420403590ba00c4635838d006a0eec1e293410c2a21fc2fe85f9117e03c4274914f282628c43f78ae104621cd48e940359d6223146358eb110fa21742858031180250f4018850b10ba31ac758887d180200d41df83c1071a0b142e54c019e4630022e5c5cb18d50b1697f82c5161235bc58942c5a076196c51982c4a07711949e24a33927628cc8784eb190ba00c4639403590ba00c430a887f118a217430a85f909de142c0188c6b180200d458c8b3716522c1c9bd9437207530062fe86bd0f7a216437c80bb03ce47d201acc6b0b9621742fe80f10c4600d41e4914f146239fc5098b08806b300401a8607058a2b2a600cb0b147a2a9c5398b1b15f250ac6004c6b9e36142a5c2d21b043209fc13d831b048d295e7588af2858b2b34a1a8ad6806b00d432d947f142e28645088a1b143a269c4f389c111c231ac5218a57058a1a1c35887f727324d745848b8515954d764578db726ba119c5518a6f0b6a2e0c4c990b1290b0a246b8521b8426486aa1ccb2f166650ac61253b593560e64564537f81aa0dba99bd4650dd21e628b5c3c100ad42a60fb90a89c031afc37b4d938792015a68fc3c11109300619e838f1b25))) (q (q (ReplayFast.packedGroup 6 0x52c4176885907de18fc3228671179a4f5426094eb05fa0be48604bcd87da496470e92690106317a176c85b27ca216469d83ef0ce2191470e84c125e1020601a885b179a1d2c9018ddb29e21e54a77808105d9227640380988103480c6ed80350e96216c04093e51a76406c44e84f128350bc65278d2e85db480c6ed80350e96216c04093e51a764a2426082f10c8a20240a987210cfe0bb42bc857110854f9602180450e4934ee31e863f02b2506c26080448103376c04088011d6e34ec0a98c4ca513480c80d80350e96216c392871f10123604152815924d6206c1fd4ea7806a1b1436386bb1d4d49ae1a18be2a4a322ec77c51e1806a1b1436386c324d61d4ca1a4c91917649425e6c03510b64a24a798bcd1bb64f9471b94f123c23244a1254ef86924d528f0c03510b62f346ed94f1251238dca7993e523c25096a12834917c5509680d93d525ea13142b5867f23d6410415251e19bb62f5c8dc801b003237525e6c03529e62f3427f861528592f36337885b179a1b0c47194f0979b2eb4337885b284a21644718349264253bc97a91e1179a4bc2a79cbbb0c7e216ca7794f18d8a1b1c6ea54ef90b621641a492f525fd4afe046808b257e18f2a76c33515f93a9e71b8e47008a00fc75340819bb62f5c8dc801b0032011404052f18e4a1c7c17d881281034bc4040526b806a1b0c36386c5177618f49ef80451c7e49aa933c4f124cd2f365d69425098a18e45e694eb9026472aa74cb330fda2cc2a29c5b111c6011401f8522a86b2eec31e93df008a00fc71f8522a84b19bc9558bad0ce22e4c14c94529c3b2e4c70e541b8e4a360438f5289806a216c35d874526c221641a58dd525ea1c9438f928924ce08f42cb8547102529d627884d714e9505e2cb85930e3d4cbe9978adca8231ac43bc5131a26222c29ffd20f089a0d2404253fda2621c5a9fccc0b165131e61a58c78a7db0a0417f43e588620f946d8856d0c814a6ea5b845f25354ed63de86bd236d4e9635e829922a21e629ccce990dee15b40374db5866a36d2997cad515b20dec5695131a93e49e422f9130a4ff4ed4590513186f62c7a74cc6fb05a21bda696c335071e3fb25ebc88302b2376c70780829107022404593f883df022c9e4403583de00d434080151b3651820f7c1ef0d0234b400a8d9b1d5918ee24b920e83df18545eb8d2d002a217487a85f90bfa0f1c51780fd26ae13cc2778e991f0219ec9f6846f05360d241fb885d1106216424d81ef0c753b96a0b8b2e81df0d2c0ad8017017e483c0c580ee9cef29345418ab7174937f65228a7b155e2e926eac04500821802696c01517ae375469686810c2a21748628f8922ba1b242a3829f1bf9375630a885d0bf217f427984ef218a47d4a3792a908de0f82696c68f0d1a4aa4237801697af2f5c00a885d11764964696886f1e663754238846f0c2a0faca088e7697af31bc00a4a57878a22fc77248df848e09f244ec08b0112056404182f1054a15ac7fb486f917622749284015802a4e921b2cb1914ae2ca202bc76512bd005602b87630c2a21744428015068648441e0885906ca38c427984ef24fe139e1a18859218a01140ad8bd70d1e17cc00b80bf06ce483a1b2c3c10686185442e86bd02ba1afc87a8f890d1a1a3c0ad8017241e10c41b29424802b015c30a885d0ec6221400a83cb10de139c4ed88dea103196c89848df8c2a21743b18885240638dc2fe85f9023e13cc27790810b5e152c99744e7a4061d8c30a885d09ce1a3434788df26c23e2435f936989ae402a9b0c6c1247d237e1a5815b01f6005c05f80d30fbe483c40d88df19ae3954751520fa6c20ff2273c5fd0bf203ec27784e7247e3e22437c61510ba015c3b18885002a0f2c901920f218a4da43408d4910de3e226a4c6c90a8e45744028d48a6d338dc2fe94d500cd437632d90dc802b005442e80570eca18544af927ea6931e94580401590ba015c3b28615185e257c8628e0311720054340868f07d621be65292a887d73e240808c92802b21bc8fa8bbb103617f443791f501fe4aa41a583eb002a0bd422653439122223c4d987a526854a2697f8644a26344c46c89289163d43161a490c4a1bb43746a75289911a353c89887a515f949fe4ed90f58bf217f443784f321e9483e30a885d281232fc26b9368a3930cd4944506b8fbe1bda7fec5270a4a15bc2d84e09a6922c5202bc057273135ce1c28e8f1ead22d64e18f571169257e1e4906a8e0f2c6c1cc8ace80af185402b88c50e0e257ca2a8ffd1c1221742fc85fd09e613bc6b990f58bb641be32290f50c7d35ce9b2885d184e35ca7fec057118a21744524fab8c0e50d24afc057118a3ff202bc70710ba015c6ea86150e0e21744af88d31ced105630384149cef17f443785db0202191431f808b21e938c629284bf1bed257e383895f0e0e015c77d936511a638c26e2c79f1b8938c642e85f909de3e247188d7308663db2718c3c11ae7302c5908af715c62c8c7d593fc9817117c38b4305871e35ca02bc61500ad03ae10b86fe80af217438380570d7e1b047c4815b11a617e42fe8e990b26191202bc6150e0e03ac182885d10b20d241a5805711a71a040e8d3391816251202bc85d1f1217e443784bb0982402c31e866f1cee41bc43d805681d70c1430a875f10ba21641a58349119221fc7c483c901d6) (ReplayFast.packedGroup 6 0x72478c44578606115c8674e4d8d76393290ec75d0c3649da78ac43d11762282732c34306de487407282d100dd358620c830f1ac21212529c41908be353c15c8a531439350658b897516092a6635e91510dfa086c10992610ad601ba500c66b0d062c32138c1170bf5099613286811d5a1aec3a3953884cb1a0478a868126761a041328a9926a50996340826514022d24138873d15de1a3c34684f70662346c8d04a018d0235043408db31c222cc2132c66b04ca39943958a009ccb19ac43383a1072a2b649898b029a831ce4a9b4a018d1e217c27b860f284e2ec46a08a2d09aa5142132c68117ea1a3434794691b662804237842d04ca30646b591fa84cb39943098265229e13549db55398d1a217c27b92f0aa6f36cc5a3553593560e0aa99c39915b53c4e3e18f13108154c610d86f88663006c198552f828e51caa96c74922ad54ae14094109403006c00b80191401065e3d98196922307244885529a80e3a2a738ce712571549e1c98feca0df056483755258d761d0c38f535b8c161814567507b81fa41ea90acb15193e2c3a880d10126b64852a91c1eb0481548658d8af921d62b3aa8fcc7d03c6091aa8ec14707b9540e3638a849edf0b0c15247a382a63252185c7a30616208a514ca2916ba540c5a44a299ede28a45785515803e5452a8dcb2f16362cb43978d14aa331814585522d8d7648b2a8bc21506e5545627790e4aa2701349d855119756085c03753059c7e4c12a87c6c30ea618ea9c2c7c5270a172a0c3c4a509564ac449882d3030e113aa86c65b28fd4fb618093eca3431d548d041258952049425251e5a3ca12a2a85d29710cd53eea7d8644a273187489c55098a02210aa83c74d0015541654d910b152d540e39e8aee9aef2b2c6bb8b08a50336c49404b67a0762d9c58252c18ec24b02a80c39507422b22a7fc21704ed53f63a386bb1d3153ee2c984c120dd34361e18d0ca41b084c90654f9837616924c1c4b313063ca2a7bc343139d53d6a5f9169250115862b0855d0d3953ce27884c4a9d72c0c39c8afca8a73aec453544f8d8a1b1c042543d8e2218f431f853f029a3adca2750678436419aa1ac6bd1d31370e2d08dc284231b0410886f8a84b0ef493d53c982ae41ba990d2c710d14bce5af873916994b8619084a304b20b52944c6c50d8e020a377c6ef054548fe1a491ac9cf7072473d520396b22d2c3d28b60a3fb08f498451e189e2147a8d0c23d0e4543061a1917f085e0b0c1fe4e6389823dc26edc6c510b134b620c8d2c996b187c23f4c798d7a49525c0c73b17010d3600f8021069a3dca5bac61f245e038c1e08e630c3e0f045ba82a311093046a2685e0971316c428f4a65877e34721c2c385196a4bca452c61b1149281e3ae8c1090370d1c5f1463b901a47f22f6c85b171117a6a0b84c1283513ee406879a82630f047f840ef94ca2cca040c035010213ec36286c70d8603bc0ac81b51a7d03be01a863b0e9613ec040885b026222fc607888110fe17a434685ed01dd17a696e8c02826318ec90180350e9613ec36186c70d8a215c040868110b6281c0ad8ea7011a202490781310bd21c8c03f8c788bd317cc2f480bf06ce2212098c48f103604c208fc6bb10b613dc30a8e310bfe221408f804e940f1b1c3628ca1140d18ee01a8751218200d427d86c30d8e1b1442b808110b61a346ed80450bd24b840ad887f0c762212860c0350ea200d427b803509f61b0c36386c510ae02046ed808d010e056c753c47707c9376e6ed807f179a1c8a6edcddb251e1c8c0428c7985e631e26edcf8305ee31e40424d3f8112020c1a583e498bb13c43924c519a7e00625f5c4f7283513ee040868f006a02043a8885b0a6e13eca0d48e388be2ca244ecb07249a2ca229bc5990b3a1c7a27dc5e909fa4eda1f2d43d07fd0bc617982f70e4107be14c87c30f25020601a885b03de480c04086c70d8653c40ad8bbb05e2191480d808d0a6e3a9a178c15b11c62eea040c03503de1d2c42d84fb1a7e0204045889c810300d442d81ef0e9613ec69f83490102114c5ed847102b22fac62882f118ba10c421783e50b5e0ca46ed8e1d8e36210a62ec349003a0ff40f28e8b280e18fa178c01d077e082c1784c518e96216c62e4beb89f602040f79203069200d442d874b17b611c40ac845317d60ff40f58c509bb7216c6284beb903618fa247c06b091d13ee01a81ef0e96216c5f58807282e1c7c32284fb23412fae0f79203010200d442d874b17b611c40ac84531bb619141a58083098231720f7c03503de02345f586c50d8e1b0c043815b177619142b58e1d20363a9e33f82a5031e113270ec1ef17d600d436386c5010e056c3228bbb0ad61b0c046808b01024aac2268f4f1e1a11da5f5c1ef0102114c01a8751006a0234045885b189e0262176c29507f907be01a82ed03de1b0c75391e102b6238e5f588e283df00d43a8808103de0d24176803510b62f6c2388ddb806a49ac9e441ef810200d442d81ef08e234ec5ed41ef83de34ee3a8803483df0bb4040803510b62f6c69d92f102b200d493581ef0c8a13049904d3b82b234ea5edd41b00fe2f6c3904d3b806a49ac42d863f0c8a206c2b585470cfe4f940c6834b1a5f483c1f042ed806a1d4401a82ed0d761b0c36386c523c219bc69b9452979b0bf440942ed806a216c040923f10b6)) (q (ReplayFast.packedGroup 6 0x216c60780811e722fac1c08e7f048a379c205865b0e162c6c19e89790812320c9a186c31002291a205c74b10b6303c5798b29072e10168cc8e8e848b3ce44bd870b166e2b745798b2908ae2a3c52c8ac3048a3d1c2028cab08151c2e32d870b159d3f3635591209eaf0ff41fb81ad18bd3ce62328f569e332ce45a187a51679303622f8b1c97d7216c606952517d6084c830882f1c05303660686bb0e962fac10986fb10b6140c43f4c0d97d6084c830882f217d2fae5f5885b0e96135c2788e451819389659486531635303635d91852a49091656e8af31652091458c4beb8e961aec42d93e50f2a30345f586bb068e38940448240981b1d2c35d885b1819132626481129c671d9461740ff866a03fa638c97528e23b3a510d15b1c660fe2366c88d1122156c0b59292865b20f47c38681198203c4366947f0c8e39f406080eb065a31c451046cd8d9a285a6b5cadd160e2ca458c80eb21e5288641e8f9b06b210642078b088177184442e8769110a257c78c80ba81d725ec6f38f871b9235ca05dc0bb09c603aa366cde7065903ae3b490cd24163af444b80ea8177184442e8769185e257c79c80bb2416178c8a792fb0ce63af47ee801d003e02cc05b94511982216492986810d9a452ca3040ff880641f451040bb8ed2257c42e8611185e433479c80bb10ba301c2798cc101fe1a440d7847509be13546b58ed3a5563b4c1fc4d6ba8c6330207fc68109be22ec308885d145a40843478fdd20ae03fca30432d907a35ca07fd17d255652d4073d20f08ed02ee308885d0ed230bc4af80bb145a19ac50a81b3084902ee3b4895f10ba184461784d5219a22ec79c8d6b2592141c05d80690cea39f49258fcd28de1094044832d25a619d445388590d963b2205dc4df1ad64b24929885d23fe176c26a88bb00de039c92580ff0176005c914889b241e11ca073c5db1176184442e8f8901ce178444d889728960bb499c91c103a148a642e91ff1176007492580ff0176005c44b915b10b21b347da87e90dc647065c78a009ad722ec30886810366109408086910bc2023444d84771ad651828b8c64724150bb61a482eca1cb51640375021945a19ac81050cd90ba229279cc7651172407a78cd1fb1832398405980ff145a1a447d8859d04c64b6a769c34b247d38c6101873b0f5e453265dc8bf19750c36327830c9c3b48a459a4df7965a192459c4dd59e722d0c3248b36970b2bf459c85b30c9225421bcc41906f1280e6d892c4922345c4071889b22d2137c2f348dfa82e152a41dccf727c120b627884d70a4517de0378c951da5088e02683c326a60c9c9928c7d00fa072411182d105860b3c97086172165088e02684bf064e0f0c9928c7d047617dc0e4806f044620b4a6184f109ae148c41d8911095a06c40c5812e907720ec726482d8786034c78c45f780d601b42d7822309c21f7c70e85228b5316bc68c88070aee210a2b7c8570989145606a882c897f185c07c411d87860134a8f827c81f303e41e1804d026a343406a81c9023a12fc28a85fb09de47d225fc11d01f24b5a08ec11d01f201341e1813501c612fc7d8872b0ec21d9c3aa87690bed12fe07c8d0d039201341e1813501aa14549df804d078603e468681c90a2a04d406a8dd5097e010a28ac20b25f20062021c04d078603e409a80d501c628244078043246e14543b087670ed2271c0119395140514565c28df6897f008440793350bfe2174348800b275e4c7c9cd411d81f234340e4804d078604d406a80e31baa10f42b7882d097e13bc08e806f042a0c8463e87550ed238c40058690897f12fc07c804d078604d406a80e31baa15bc277882c897f03e42fd411d89a6149429087670b524d742b888a681f30f0c026861701f204743b4800b22de03ec07e8dd511be10f42b7804109de433473590e51a420db44298115042a09ac03784a309a612fc28a8520a19b185c07c811d0ed2002c8b78dd511be03ec2b7804109de03f402686911c6302342c782470a4247048664b9d8af219e225fc0fd01f603e408e87690016185c6ea815f078601345ce831b05f209d48e0820b00de0104269853d09de12fc2624b9d9f0211e4279842706860ff414c82a100de01042698b9c9bab0f0c06f8d138396256228ac515098a159c2c5854c897f13bc07e80f9023a1da40058617009a214c25f95150a42163c3484ba396ba2d4c5d18b5891bf45bc08e87610ed203e43b394d88bef515470893a08adf082c1a2843d267d047607e86170ade17dc08e84f31f01047630b85f7023a0c6c63e820b01f613bc2f98dd48adf03e430b83c3009a038c06f811511be51bc2b784ef0a49237e010820b2436344c00c84f31bed15bea3784d3126201bc19088de81f3185c1e1804d0eaa4c749a980f91f0213d42fb85270a4a038ca37859109ae38c467140f98eaa0f0c026931d0c2e03e40d881c90106256427880df0a4e14942b79427926238340375353847a0c6c13e533b84ae1c9268cc4f50b52148a46fc8df0e3b0234044831b04fa01fc25145f7878601344ac85270a4a072c2b7849992624c3c037411d87860134047811d04fa12642f7c61712b104762f783c310aa0dc412b820b011e3bdc02681c9093a3464026811d0bee08f438e807d0b52149a2fbc247011a0bec79b85f71ff917be1e1804d025e17bc4ac4f1981f2) (ReplayFast.packedGroup 6 0x10c1a1843300da01a43e682c71cca489c1fe8a0910e605642ed847710b2513c4698cc089872ea445c88bb00860d0c21988971886478c5f38ebd0cea299433982c3052a013c1b69061101e21f44398b7710b2022c26191d097cf54a40f282c3101e30ec0c68be706de1afc43988589877203c074806f06de47642ba887b1c012ea621988a318762ea4621c66b010130ee21988a1114615e444e8343003a2f9c7a9806f22b202d49414be780d206348ec4ba9886622844518579113a0d0c8f182c71d7a01bca94818d03ca4762021c34308660f041b780d506da482404080df14120794161804296ef0d0c0af920f08ee38ba407c087010a020c00b404386860f041b780d501be4824040885d0c32203c04380830085203e1a18859101e1b2407e815f17a128261a1843314112a261a1843306da0dbc5448fa101ca28269599226940b0d0c21983bf249251641b78e6501ba03943e5915902be02240d682a5244d27e630884f70ea239844e3cfb11ff926e65928db3115a2c8c3618448936325bc699489d868610cc45088a3182632543ed8183280e084c5e845bd888622822c2c73d282915862b085cc866325c43fe85850e1901163e286bd21fd00fe318855b1119008e00b85bd007e008a00dc6490b6630ea00cc9a722cd005e19880190036005c0228f811806185401a86910bf50cc600c801b002e217419845c98c3632ea198c6111f11027622f838f066a0de204dd21d14e101f62e4835a807f006c3018017003200fc42e8f88807f180c00c801b002e01147c09335007e180c00d8019002e002c021c69123e900fe2de86030032006c00b8045007e3e0403e85250c0a026c504809d09c6010a04dc80f10be1c92011c86900462dcc04d402390ca1cac1c6801b0032005c01f807d004602745b887370662310c4dc40238e560e3400d8019002e00fc03e839f13724c9413d80231362375a2e1c069053249a2226c8bd1db5010e2de801b0032005c4e3872f008a219c43293f5073e0e541d086031372403402189f886cb0efc6c8419f90ba0d94202803501022d5c90b8365080a02045ab8035033e123a1b2c44d24520d92247c8c5212d113642e844d077e38cc9c9444d889a21742e188c50eae3bc41e5923f253e1d5c63c444d889a2d5442d875310fe48fc462444d90ba11341e491a3110a1d94462444d8e022c1c594838f15ba070c6b5889d044e091494f90c5169a1aa43808b07066a2ca41c7845f140a1134200848f250e121c4bd891312a6379c1ac8305018203c42f1932d0bfe37ec283806f059609e2502c4750d1e2f5a226cb7709e6431470c829f089a0faa44ecb29160e0e3c6b58add08be22746f3897b11f239a488c840116862d6c8628b7709de281422692a9053e11d423b4b778bf217fc347868d0bb63e046a2920e86cb184442e8b2908be0d941e58fe521450d96308885d06ca2ddc35e8cbf17523dfc26e8f3c96ef18449fc875716ed0d965aa861110ba2d3494f8365068643147b98be7140a0374925c5e30aea39f25bbd2550d7e1b042718b7714090d96579873104623e1c1b2868112c24b245e4943297cf184442e8431218a2f9c502523f90b6295c914ced9165135ae58383351ad547fe1cd9048808303f407d8c51008147ee42f871f261653c28e0c85f0be606cca0d51a98a6e506c0d99334a31b16cc324868312a1461642e8c26a2fb0efc636517589ee37d4705859125e1458e9368faca213216c35d8fe9219f499439250cd90ae10c48bf872707fa483c3c292f6a193171c85a80fd25d1422e21e87cf233941862ba8373280e177433c502189ba17946d886fc9a3b0edc68e4f7f9c9605745cb8f8909ba2a648644f67a29a458a20ec88b1b220efc0cf841d19b71a047304be78686007406e8be70bc617848ec8575181f01a433e441d9b220efc445819f0c36336c90883c1071a1d2c42d8c0f1bea398427b8c1923f616b441a872303664f7403f869129ee10747b38f7e9db333347304be79db2385220eca4717d61d2c42d8c0f111a2f9c3ce8e890d86200420e84c10f213d9e79c8c83067a18447fd4ea58d062d0a6c8c615221130be4da8a170c5618b47ea86cc94b31b1c944944f010e4a3a523c74b10b6291c30a8c2e938b1b144e24a478c8e102c5239109078239f406e91fa948f186c20549c589764632385c4571635102e0cf86151d49067e3a5885b181e067c2028dd517d61d2c1c0885b181e102c5518a6f14722b3458f8b1b163a181c34185b309ee3a2459186ab1b2222b43fd8a170ff203d47a388fa88171d2c1c0840b1cd22b42205c74b07023d9c6ea8beb009e102c22bce691655102e22f81c30c0e39a465588af14ee290459c8aab08161a944de89c519062384446917509161edc16e897e881716846fa4405965209167348b42833f1d2c42d8c0f17d60e0450f8081048a10740cf8a1717ce2ca465083038d0217b20cfcde7033e2b745948b19073210120cfcde7134e3ce4205819f13162c3c51a8a6b153e2c245708acb1ece4a8c181441d8e96216c74486c31ef2206c02243038386181c50e88e11e8e32ac867848706120c0c20e897f214216dc7e0419f9bce3ce40cf8acd15c60cf41ce91a8833f3ce47b38409127628cc5c78a11067a3a3c52f8a9312ce37740cf8cab2115102e58d8acf0e0e28cc58542458e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c94fc5e10aea178a705ce6915ed22e6040867718de492445c929f1373328445686e313721fa4705529f8d021a0c59f929f0bda2cea94fc6830fde4a3e60688aea50b02045958c6f250739a458d526d87fa0fdc0d68476a4cb15ac9294b8595a62e1458f525b9d922282924c85d29cd48fe19a94dca4534ac445d9464a43319b401a5209885a324478688bb10de1f2c96751f581b6020a736c42d07ed2eee19a8e6c8e231c445dd80829adb535c5aa4caf9ada32ba8f9c4dd0df53e5635d8d310df215dc90c41cda98e0732285c2a128150f8635e850b0f7a4ed40f787910f26008c7ca93c5177652340c683e0a3df1934892d1251e2140463599010a3c7138c96051d189e246b626a851e87eb01b414a843107e9468e99a91c12859460686691338c064c0287fc6f90dee086c272806ea1cb1fb456b50cda6b6510a806c6bb0e8e3f2a7f2c2d1043d3f2e29b941a9f271d247c94e959d2a2ce27c0c6c30ada494c7c04e838d062ce270ec9ed148937de2b7836c993f21541b6426b84d64cea60bc47107ed2e86405880d0045097638f825d0e511f9e23880228a2b01ac034843b01be4c9c3f341c7897e071a24cc8570d8a1b1c28a8d2086c71c844c88812838f0d8c3aa885f038e10f404383b7182e15e496f837506de3f2c24c885725ea0624392825709590d8e0e3843d076e0d1c690836d01b20b440378579182d071e3aa885f038d09ee1308869193e537a0e3c8bd087a0edc0e38f6d04f6215c1a386f125ea4bc404585371d0509ee21e83b71eda22f40438d2110b23d54362915928de527477742619ec240320e3c6c310b22e4c44b81c7030a036406086c30c761f1445e827b087a021c1db879d068a0d0c1b18ba125ea496c7f2871f0e4a022c3f4877f098a131c72e84a3060209847fe86031bee27d497588af26ce11944118739162d37de4d38df71c3a175459a4df7934e21946c885d50ba237dc2d98e958e722cfa72ec1b51cb9071e361863b172610f41db837506de3f2c1a1834717424bd47f28725038e095c74a50a3993e40369c088689fcb1b0c01185e923013e4e35d927a8de3215c1a2834727a909ee42d87531efd021e1db80871db615dc2b685790de209ec21e8f9306d93dfe45d8c748a231fb45ae427b810e3b6c2bb85790de239141db8f7f0476082c36381f51fae1f743c085df0eaa09ec28887229faf1d3c19382769eff021c76d85770ada3dfa7c9c20b1eff020c042c6c529e5020e04180849db70edc7d3893121c9021e42b8855068a0d1c3aa93e509aa1d5442a8347068a215c9f28f7f010e1d5476d8e450fba0c9c42a8347068a215c9f283b7126213c4a79871f0bd220bc7c940878eaa3b6c42a8347068a215c9f283b7190a13547228fd70fc20b440434fd790ae3dfa043c7e1064209dc11e84f129e61c7ca0b8812810b021c04280229f2712b40d381869db73b6c1a2885501ba1b0c9f284d509e253cc7c0c77f0e3d3dfe2b694f29db71b0c3aa8f8110aa18ec76d927d1efd3e061db836f1dee36c42bb85e49eff0edc93894051dee1f9c40091f29db70edc938805d1d7a34847e583471f2646b274ac191035a128a745c8010d861f0442185670f2139960a686429c574ac423884a89c332cd43298b409c2b202440380229c0313d47c64dfb8d8644ca6ebd1a1004536465968739166535ae160832a9a6703940374d078d063c1a66bce2b1d1d33163e78cc49887181458d4c3b8b664262604d28d2625300e2ba8be7831e19f25d4c1fd001246ec1ab81751fad2dde1de804d0ec20864a12921b276234c442a834709ae4f92544c0fd18310036946800c940b00e401d86ae85d322b417488b091a71d4c5fc48738ec233e2438c6bd0f8a203e44f86f70ddb15d468346eb877630f2261c5770bbd02ce375880f016503a6046847681671bac2618ba901d222ec0218343086621c47aa80b3241e217423b82b721591bae021843306864a1402786eb0bce03a400e8ba910ba216465f8873029e02d464a836f17fa3f3c43d887d0dda19e42b8852890e70d0c21983fd17a201a403682c70cf23f3a438c5e701d200741a1843323b201b4034867929e9203e26180e910ba179c5d488bb068610cc70a8611017611d47d0847707fa023405c8e948dd703a45d483430866037470a836f043621f475e85e08bcf03a400f801d175222ec0408c431776335c3788c0920ad130e074801d068610cc65180b507ce4762074cba9117222ec02183430866130c7e785e70dd6203c1b780e91eaa3b241fe920f1c5e1e1423b82b7036221cc438885890e721742fe480f97521bac2f3808109863f3c45c88bb068610cc1df8873101e3a2c0358069219a2162407c34308660b447d0821f244e0ff47ab8a09004207a40d6806b1d9211dc3cd808d0a911bae37584c31f9e1f1421983430bce2ea445c88bb00863d549078e2f08a611dc0d88c030e2d1bae219834309863f3c5d4836f17fa21cc37588588bcf130c7e78ba90866203c64a87d901ca39945fe887d0dea179a407c80f09863f3c5d488b9068610cc469861b140a01bc3f080e505424762502cba9008615dc2b9914f140a013c544887b0a51234e5d4880f09863f3c1a18433244e0ff40d688d306de39948f7857714cb186c8a748d386860ff443e85df0bc215dc393480f89863f3c5d488b91176) (q (ReplayFast.packedGroup 6 0x6be52c875310b621fc05c810f078a231441a81af04c61c6c29341af8ea6206c52c885b10fe02e408783c5118a20d48e888371c2a265c5058725035e2164121808325f6141c96941af8ea6206c52c885b10fe02e408783c5118a20d48e88e150fd21a040da81af116a53bc69f4a59821e0f1405c875310b621fc52c8a6502ae237a532c4f50e46098c29385ad1189055e0ab802294b308f496d41578de21b1c42b810f078a055c1218681036a0f947c349978c3e262e1e4810e903700d496b881a91bf265c671481b806a216c1a38a57068e00d440d85ed25b61a3c70a481b810245f479c883d0172089c5ab898b142e28746f388e12a6a3e6a2f3cb1b161653a46db434798de02e4153c48f0069090e00f808b279102e62f380b9175a206c15388df0886090c10a83bf269a0dd41a392de94a7013c97c48df91be02e440d8e050bce19bc01a875303da17b427b86151a6e1a345c448df91be179c01a88bb212d02e605c881b8bce00d442d942b048738142f380350ea217b408f9538817302e48be85e7006a090c05c881b0bce00d43a8811e9417216c90b40b9941602e431e86811c0a3c1a05cca0b0bce0204121801f006a216c529854b0b2a164c31f80b90c01294e2b694529417179c01a8d2911763be4451804f188215cc6fa424384860a9e2f393670069090e7028243054e3b2445381810c851bc636286c701050a9e12185e7006a216c04082a70de2376c04146f18486179c01a8081054e4d522f4c6c710b1090e70285e7006a216c50585e90a76020c3638243114e02046948ebb0de22162505c5e71a75090e70285e7006a216c2b685e90ea61d143f08ec905a6228c43d82431176237e70285e701022fba2f4c5e91cc6296446f471389fa3dc22f4c59710264e44044944f0bd1111e0c582cf06d6111a2f3c5e714ca4d0482845e78cd632445298b231c0a2c942f38af7017618449058e7d15c6323c06080e114162c7c10187132235323e335900494a7186c7028c0b0cd6177c991815b10b653bc26a8f889417139464a92ac93730ff490782a493574a9c75e87db2409257e19a870b8746294a2a7c33508be33621f5c3a3171a10647188a1686ff49fc59442f995922fe4565426d9636355c5664259866a006a0fad393166107ae3af895f03d607b6010801f10ba185427785f90bfe06cc1f541eb83ea4d9c42e8c8f0ebe4924636825903da11cc17c8f7706921b040f5837f24d907b60fa8c6d04b249243af826d0d8207ac0f6854f1afe1be2136c1f518da098c42e875f12be381430a930b09e602ec9b38035048e020c136808905e64ca434885db1bc907d60fa826c8a9f4d9c42e8c8f0ebe08342e5854e8cf7459c2d991208b3f47544d58af684db4d9c05d8e05006a2174647875f18da18542a786bd0f8a172c37b826d266e1384929930a8a9f38149b841f581764d9c01a885d191e1d7c4af81f50d7a1c2c05d80350166153c05d80350b3e2cec60691188b3f381434189b88a9f2c8c56b8b3d231a2c020fac0bb1c0a4d9c01a885d191e1d7ca588083069208340fa94310b961bec37c8a0b0536492430a85f709c2226413c854f0a0e145c33d938900464cf42cf539395ae2cf48b38b00a713052c15b938907f14e1611d9236a6cf1aec7f4c4f7132e3fa29adcb292a1a2c6a879cb3b0b662cba7e6c5b911dd2e1679c8b851f9a1c2c2d98b1d03fe2c327e6cafb0b662be25c2cb851f9a2bec853d01d15e93f3641e90a716462c6c58e8fcd22cd429e41e933f21e61aac85350f3924225ec879533f9cd22c3299dc08b0112205a996c20300354a2658e8459161902fe05f8082a113422494441f1830647ac1fc81f105492e167418b851659429e5918e6916791bb6376889e932f18543a884f70bda16748d1468b868610cc5fe83fd016a05fc50445838b060a2c4a3899700f61a2c85353278eb2526224dc843093620fa992caed0f4a2ba292dc4dd0df92a663e286bd00224e1454c50cfa19e1c7a7f7c3451fdd3dae34f94f90d392e764518b9d11411116222925a9e2b22ec21e8faf1e2a3d4c3e68f6aa63b0f1c6b350e381be438a985c9c70bf14be630a875d1bea13dc85f85911ff94bde99b94171e4536e63af8db8a5eb1b0410e4e3d8d7638f2978c34520c30d1c0414a99a0c2229a003c89d0f8a48046098007031e2a6206cc0d901054bae3ed9530a5d33d541b74c8f9176323a970c85d172d3fbe1a1834724c212f40414fd18d7a1ef47f742ef894e12b4177832a9ed706341dd8fd118923daa96bc75312bd4b3e5e9857500894b169ff920f03e20d2e1a58082a567186c63c51619e46165c3c948038d7a431465f900b0696137404147f190062014011457d8e5a1fc42be882081d3022c074495b8722256a681c8cd0996233a4adc3351a06256c5da50ad86860ff27dbc33d22c23eda63dc7930b2e1e62273cc7b10ba0d0c046829f241e0fdc17e85db215a0dcc1b790c510b2139c10f8fe50d9218440368fb501021522954c7930f3615b42a444e7811a0d0c86288590bfe087c7f286c909ce01b42a48fb4a15b0d0c907885d016a3d543088f73218a3e2263dcc7b10ba0d0c9368fa105420dcc42c86c9010651bc05a83f92552008c0da90aca553022c23b4c7b90ba0d0c781842707763e841b783f7182e0ff423780231eaa176c63d43678862) (ReplayFast.packedGroup 6 0x1f1c3ce86bd103a1454005948902ba180c06d885507b6223450b8de7182a4334a1292cd1c1227543028f0e982b4a3460a43db8c06191c1ed8c1581ca17821edd0cd281e522ca1292cd06322dea06dc6030d7a216406d940c82bb1ef48a8822b0f8a017c28a948900161af40ae885510d221941c683db0e7e49ec3998aea82bb017c35e8e4b02ba020c06dc4d729a9003635e800d01b5145602f822b0f92145241cc4bf152d207602f87c50f7a08ac3e4944126d62d5428ac6bd0a2a151c41c84fd22ba410427d45158d7a217c06dc85902ba418202fc05f0a2a1f249468d2680bf14543e4928d22a2017c11587bd01b64e0c51894131f4a12a66778ae081b71f2428a84a90f8e1f148f880db041a3d2206dc7c904561454006928d22a2020c06d90648a2b1f14115879d0a2a207460a8b61162e2c1459a8c8915b5305635e879d0f8a08ac40e84a90e8a305417c4d538cb6355a17cd37b1462500417c8e7f15ea363c30380cb142e269c4a985d521522eea60ac7bd0f8a12a430a871b821e1c6c60a4c8981960e4c4ba481d8a2a12a43e287bd0456207453ad3831c36420a40ec51509521f1411587c70f9247c435e92d7162e270c340885f20f618ee31d80988a2b1f143de822b22a205943ce851516062c1c57a8a6715f2363c32d86052092286c4e08e11221a3d1464483a116e62e3c492881d0d491456115851523ae2c2a28ac8610a2a433478e45158f8e1f243e284a9146247c43de8f1d0c06013485f84f710163ff2254c7c50f7a08ac3e491510f8e12a428a8a751a5f2c0c8eb8b3294eb218453a90cd16e22b546a98afe94eb29d459791d715fd29d6a2f873310c223043ce8d2f184a114c53a838d07864124a004d2f8fde1ccca3e8ed516e21a644564a758f3a072c0c384a7060210048cf4515a51a29d428a4c09a1be2b2a53aca7515fe2dc430180431d6529d602f85eb21962dc22f5d0df15a9145658190df00be2b62254c7bd045612a45ae8b15160600d45fc875f19b112a6254822b006a521a254c22b0f924a34693948687b70e7c577839b07422c9428a8ad882a30544041432ba43603641b7400d8a8e1374006422b845617ac040422b8f7a0f6c34087c704562d7445888ad08a637fc3f7907716a629d41a5422b87b61a04458915107b6054c229822b08020fec1fc834b053e4572115c6bd0f7a1f1c8a887c904560f6c34087c5118230242f5832b0f3a223c50d89c11a5e2c0c32d86051c2212a44564d2f8d7a1ef43e391510f9208ac1ed86810f8a23042f591d7065512a640e869c8657054c57c8d2f116222b43f4879b053e114c86f8acf0656117c58d432ba562097c0e5832b095134be2a38787069632941ff45eb87b645440a987c90bd5302611587c507b645440a987c916c2302459b85eba51a190c2a3878706960ff49998cbf0bd6326a604d1d7160d0f6e8a8815307b6142c0c7863e87b745440a98c4d06961f243e287111812020c6d8818d1a5d08ae8a881530f9208ac3c3864522a2054c3e384310686483c15b8c99004508ae35e822b07b5302638885450c8a060c0ad806f158a020a1a5c3490695282626b91e08133008c40580988873063475e866b01ba0b0c50443318af2129c2528189059a01ba189c0f10d5d010e070866d0bc100c60188043167e35fc01a83c701362d2421c8b0316a21884189833117530cd435483910e624052189c03100862cfc6bf803508722c0c19a831288730f1c6048b7501c610e4047431380620f1c6bf8043167e00d404d8b4916a2040c55d8a8706260cc66368aee8627275c4ae893704620e443988df5045e0cc487e90c6808700c47998031078e010c78d8b48808700c445d8b5f0c9a010c0818d7f16a20cd423d8abb150e29443548f8915de0e44398820319fa107c210824f1992320c66889a1208e421c5d48fcc849f1cc4118893712ba275c12790fd045e0cc41894f8980620f1c6364df584620e44398911081f33c54961404390ba00c41e38621160603e46bf8b5114da30f45af8683138651241a184271f7a188c0218fa126fe109c8568c1702bd010e8a293f68063010c78f8df50061376e1cb8dda80872bbc6bf8b5104622c941cb803115762a1c528927900861d74550838116052a865509172808749e4018888b15de2c943108abb150e29445a48d3b16060f040214ebb811249b269dc397066a34ea021c85d1d3900c66bf8b5f1d762c0c1c080430dc61a043418031167d3aee77d834f28262d7c6bf8ebb167e3be634186e29d77188401a914f1bf2137c9554e639c6210d44738ebd113d38c645186751ea538b67f084e3112e3f9c64a4e1ba08623126fcc61f017219ac51680e10fd537d644588c49a77080c69d4de590b6386a6edc419066a38b26bfc7510b8e237c07dc0fb25b933f667e83569a770ae420c8f5896c71d445b14d298876128a5edc1b517b51e263b48c6d069e0f241e28ad9164a336459987890102463459f4cd9817622d2647ca7100692fbe94685df0bc24c8c26f87269713038c8c84b578c363a72532c61b1111282e3b48a0a94b33bf43788c2a9417206c05c88b58c22217480f8837910a1c6e1e288c48de31a0427492c882af206c30d81568a0f215c6fc86f0835f385439141578ea6216c05c810f10fe0f1452c81af118a202440381568487090c32293c325f5))) (q (q (ReplayFast.packedGroup 6 0x414653805e820b017c6b9805f0d2e157402f81050a9e199c02787450c36138c292852909ea01922aec05f10b61722082c05f10b604142e48b14820b017c34b8b0f0cce2b849e0883d0e76153c565866715ea0ea458c87af02e6017c42d8a35153e29ac4468cfd142e107c210891312a61b8436d835b0d4e030c08286ad044e23ac2ae89cd0fd2462a2a7c05f132e2b843338af502e6410c584854f1632376c6968b0f018241e22a7c05f20862c242a78cfb0c3e38b22a7c05f132e2b847028b15061e199c57a93c10a9e10046fc933e8ccf199c908805f13f22c54702841d163127e602f881913f1199e540805e845b3de404141739aee2c2c30d8173162a381458c8d771616017c5238af50e96191c42d8a35153e29ac43f85e1117e030404e8b0882e705cc116864b161a35dc585865f1632415460288991bf22064616866715c130166bb8b0b02e608b432f8b190c962c3406e8b090aca154c40c8647114e52fc2008af51e7230b45708c051a4e2c3a616c05f0ea633620b9c64700be216c0b286610c9e05cc0bc817716322c3406e80b916121b0c5c9885903e60ccc9788f3915ea0e3c83e8486845b35dc585805f045a2c246168b191ae722ec67dc61b1bc530b667d822d16122b8440c8d771616191c02f861b1502349c2f085df071a0eec587900f0182131c57a883d27821cec616905a99f708b45848d771616017c34bc3c5150108b640c8d771616017c42d847b0ea2186c43f88c5045a199c66c8ae08ccf206402f824908bb013c4fc422d80be35dc5858a81071a11ec4cb813115c220f479c830f08ba33ec02f8d771616265c570830f11162a7c535822d09161a5c650422d92f6379c6d08e69045a199a22ec47b00be11744bd8de7233235ca6bbc5bf0c9239fc586805f185f02e4344c6c309d31d4446f405f89d2206402f80350d122c32274cb1500be00d458686831b363e1a07cc8e11aed0196271935d0b6233e437f806d25e9017e588805f15c213a458a873501f21fbc0328b09185e013c30d8a0709c61d7428a88bb0a522c4c9118b190b421e847704c2f9fce03e2274c05f15c23bc457a8f9b117e2c241cb8f3901f21d5c58882310c36026c27192112812149458984e9185e32e27cdca0701f13bc67028b1901f22c4402f8ae104623bc445f8a07a43a281a778ca35153e29ac5848f391541017e05d8b1900be0cb458a405f9de20f1402f8b109de3026c07c4e318c223bc2501c6bf010520ce7188a03240103e658788331c0a2c6407c8b11065a2b843988f9a865b184442e80571c66295c2cf832c9f3720cc5888b0f01f208c43b1861110ba221443f838d117e3ce46178ceb09d246d49644c2f93ba25941c48dc91f0d20ce5888b1528921fbc58c8689161a037441946899622338458a40f981f22b2c01a8b0b161a2c3c32486830c0e3e1c23d8b110b661aa451a8a9f14d63d1c34482e928c223ec70280f5163226fc50b8ec11f3630bc41e94dc81f300d45858b0d162203e478fce69161103e658685b3161e1aa41e38a2f0c422c54a24872d0fde2c6461e88bb01f23c7c41e8c6515c13f9e1e3809a9f9b187c44249b78d065182425c1fd109612c2333c8f7136e199a16ec58905ba23da240d2f106e50d5630a885d18c6013c3a884f7261505d60ba848106aa4a4a7cdc47b0ca616cc1a78a35153e224444687b7252605d40b585cf134625bc341912c9f131fd423088ae9a6b1a1c69a484b9096213c8234f4b9b821b6c36c81fd1a053d2626a85de9e671b14363946e9e3b066c0d093cc9e1f493c8918a0e9dab183c92a44c98992173a141cf4b05052a861c78aa081f3381407c4385866a0e122a7c38f0a9d15f6354857c9d0b546490a4d618746358207fc38f01fd271601089c49a7f055469f47b18e5a1ec2205ce8506950fd61a483f486cb48a4648415b86ca102a06ed2590171020e06e8082829f053c041415582aa020a069c0d30105035e06b808281ab035404140ed82b6020a05ec0bd010502de05b8082816b02d404140a18142020a00fc01f01d9057e00f815e803b00740af4101803a0402712ce251639392e27986170bf5386e5bd88670e6e2bba694c3b71a5138266508b289adb3a946b64c898f8a036c3de8e79118a4922536c34b197d125e3af92b285f32bec5fc8b0c82bb00c456c40db8a2a057406d875d10ba185478d935710fe12443ae87c50f3a1af4536887f092e0be47668cbf26d20d2a28ac75d2565112622488ae81b71ef43e2815d0a2a1e7400680db1912135c1a586bd1cad36e65288a8715762d7c0188b0315b249e459291c9166532260ae86bd0eba402c37d81e71cad036e06d94128a2b487428a40dba9063ce4a0080db00be4caa60acb1d0b662c6a53cccf104d90bfe14f82fe9103115495d4877966e2cac5858acf25762c6a40ece4b1ee6020a0aec6bd25c221740ae881d077629c240ec15d10ba1f143de8515918a281a0aec85d0f8a00343de879d1c6a1d744628db902ba22021edc68315cd0b663418ad0820b379c49c839d04a204141c3415d87763ce4a4180db02ba50e43298b3f207a2c320aed32b165d036e44688af142e28742248de711c238243f78b1114f22baa02fc7ef13a900363e491510456017c06d8515006a486416c80e5001a1bd42f0885510ee0dc206dc05f0f8a1ef411587c922a2) (ReplayFast.packedGroup 6 0x1b14363808283eb1fb47f38b5b0fe61fd480690bb12ea26fc4de89a719063d347b281f51036223432f8f471ced206e3f68fe716b64ce43ce8fe1103507d65ad89b303ea02049e549758fda3f9c5ad900d217643943f987f51ffa53a44d98607019634d419a83931fda25d4210841f0f6639da4baccaf12ea368459e4ffda67211747fe908d0d2e4ce2806cf9b2672216c7fe908d18630eec6184ffd9fce4ce423d848e9fcf02e47f18fe70fda1a0c11f4fe7a672216c7cd8d67078e15727f1cb3f0fda2cf27ebcb1d0c9a2ca27cdc75126713d8e73f85a708a6315c3884f19964229fc5598a49293e34ea778c7451fc53b863a9885d0d86543c4008795102e50f40114e2590021e4a638c0d9017d2efe5df920f0c7e190c2ca8022977f05645df4ab98fda2ae24dccfdd14411b9e57b83351c4a2c9c36086bf0bbe178c79e80c101ae02d42cf86e7210a215c3ce8db10af232540378b29058e0ff463846e790a6389459386bf0d82178c06b859f016a177c3238f3d15ee1af442b81f70dce22141e582171d7a2ca42288cf31372017a712cc9b15ee1b0435f84e30bc6035c86f8acc9937280c868458d8b1a086c64d85e306de1374978458d86e238941ba427381a20024139406589c61d7430d85290a4a16340324e7fa996169c29f87c10cd2190c0f980ec9c4b215c81092f09c473af42218e2294071b045014e238cea3af464a821b1c460dcc42b925b25e1388e75e821b0cea32542ee86fd23a6280a6fcc85f0b8e185c07e900d2859376e50f834a9b9f28c46d0c08100bd360e83188ae9b031bec37f86c10d7e1f7c3e9842b029e26e2696cd9f1d2251425e7d339179e319c7124bcf8e2e527c22f94b7179e373a684c18b07f5341616383fa9713195c4774b858f5e2f62564c653127529661c8839d159128d656880cb165523b650b8f4711d927e64c589d714b1262e6648c830db22234263917080ff222c4fc920310362e144c58d2d0f4a2adc541807f28f634247b1845f171228d469d805726492e2644589f924062e144c58f630ec60e025c2c88b13f2480c5c48b85020634143418f190d02186c42e90f49a0b01fc40d829c9713222c4fc920300fe206c2df80351e321a0c14e4845891a0c044224a89877a2e224fcc9f9170a181403f8b7328f527e64fc8a890e5e34126b9c4ef2359341603f881b26c64a6c45749f980fe51ec445886710ca0e344fc83b3074e180c4c58a351c460134071928b2321283691c889084fb0cd41018ba9049d01fe445807f2406366c7b1407f90362a246b9872f26c63d8c94b83270e560984682811d0c2e31f425f804d078641240468089141a09f45c2807f1b024d7c94388af08ca376c1fd8d77213a035c09a4d7789de135489c4d7390ce2194708860b170a262c8b783951469341613084bf28512a266c1881b903651ec4458a891aee480a40dcd0511162a249018f631b4222fca3d8d731ec6222c54492030e96216c40d8da1117e37e4308888502ae10741e54df991162a24901881b1ec6368445f929b28f61d2c42d89971f9a0f04518805f1cd222c478c86810e264b24a7780ed29f5206e4458a8924063d8c6d088bf28f6206c6b94da191162a2484b920295133684a3d8b731ec6182c3028e7f13162e145448e149b4336846fc860b0c0a262c5448b849bf336840458df911163d8c43489f90742088c4c54da19dc2008c7b18e151bf239fc27f87950e461b1c1208da10b1e47ec480898a9dc33d8c70a8e7f11160c7c434838d13f20e8411e8dab131539fe7b1860b0c0a262c9038b849c5b16b40114df98e9a3d8a6f1c1591721376e58987a5161d36867b183270f3a1d9c42148178d1e1a3401144939082124c40b4d83968a1e945a74d778a9e3d8a264c0cb099135ce7348f189a5b3d8c5179364903700d40ad80811036329e518805e985b082c7eb40fb90be4cd42fc80fd01f63f2a020c4fd09fe217c0204c059c2a210a523c7ad0f4a37f24fcca4713f24c925c2cb310f4a2cb2523caf313f3291c4fc938d073e28bc9014a47948e2bcc1cb8b28948f4c945238397163d291e99287a5072e2c8a51ad34915f927e64fc8af3073a2b724fcd325073a262e56b87a515a525c6192806e912b22540d5801c912b42740d5815e90eb25c43fe8d828dc31d2400546dd83fa1b72333c395066a43f227acdfb1e262252082c05f162e0e6c0828b0882e70a3c0f0410580be2c5c1ca83a110ea2bd425f8aca80bf017c3a8810502e613d402f855d90b6185427b930b009e0f1408743479e364be41e2804e820b15740b98acb09ea041402f885b0c2a13dc9859211009e098c9b392370d860d1c5c2455d80be216c618417380be05cc0988af482e7017c42d817316324c74082805f25ae3ce408f8b6282e713d458a8173161e15745848b8d19062c241c7833500be216c30c8f391ff51576821805e82e7017c821861902e62c2402f885b146a2a7c53586e089eb05cc02f885b146a2a7c5358e05163218542ae8b090cce2fac57a84f515961b8623f895f15c1199e7028b1900be199c20e8af48ccf157402f866715962c3c58486151c0a2c640b98ddb13162b82333c55d09ea2c222aec05f0a9f22fc84b44f59c0a2c640828b0b02e6017c23d841d27f62bd2082c1051612199c57a817309ea2c647c38dc9142513d605d854f0cce)) (q (ReplayFast.packedGroup 6 0x216c641840f11160f4c927879d171a1b3c9ed934316661b0c40088bf0e9613d43c94b8d9906103c4488647249e1e747a6865f147a00d407f8cd1066e0d3c1e98b2d0e8a1aec37c81f71bb20d741c68de5117e2ccc9ec8f6503e6500446a820d120e0284564c39301a1281e2cb8c8311160d3c1e9935a8c4f320c4458dd5175d165e4b48c83066e2e2c22c8d4f0f3a283c9bc82810b2e189c367807f1fce22cc5038b2f006a1aa483b8b2a940f320c6a7864719a2281a55bc8850bc20e347924a07881e0cdc30d85e101820e3c1ac48b38d863892313cc8317160cdc4b4845913d6353c2b280ff26f205b4668838f183a23cc5ff8a0f125e07649ac82068b2f320c6a7896908b24de40b68b8b0aca283c19b89eb01fe334420785970052029447988ef11d624bc4a389051232281c4598b8d0c4e37641d280d1159217140a3807903be2682313c1d90c4e081a459cb331a9a0572313cd4f02da0d3c1e982492826462415780790fea051c31388b2940f320c5c58d4f0aca25a422c937902da0cdc4f580ff081e334450785970182191c73e459786b20d741d183a5005607640ae88f3171a165a07fca0715463f9c5538f2b157e024c6418d4f0c8e39f406080fe940f3f9c5538f2b157e334455b88bf20aa2ffc5328a970406281c5574ab7a0f6030455d8fe7154e3cac55f8cd11906103c92788911e761e743d78647156e2abc35e907d17fe07dc97686f8a0fb0e4c549861f0bc141ee7f38aa71e562afc03a807300e20154028805319a2320c207833706b20d741c681f720aa2aec1c88393152e2a4c30f8997157a0dec557924f0ebe23243ce88530df14156517839315253cae668840f066e41540608f2aa0ef18a44d050559fce2a9c641840f1122191c806c60f0bc13f9e641802e83b71b440ed4fe3a51a273c8ad85db19813e7626a8d9f0bc53c5607683fc9d8b0d2c1fe4e83a2d236641b64e65a7be415c3214e35a0364afa5dcc1591771373e3a7800a9b834bc442c4bc58c2e148429484f7001504067308c19036604025d2c60f261a2ec42f18f3d009e020c03784ef20192e067ed8066945b1d1c0054597925e081a28ec51d113d14ce29f87cb0cde3e721edc18f031639942a380be868f035c2f1430d80421b2c2cb42cf859e062c03740b790b2079c05b8a2d0bc62314151887e854f03b43218ec5177d08be11782d9118a0a9c84b871b0dc50a9e153822f87760b641a3872b0ea200d41ed94551baa1c6c6e7876d1ada14cc5438a5115762bbc5a4815d167e2d4414686070b661aa4a498bc5137a275c69a830d045e322c5d245338a66337c5a24533806a0dec3d790f315d62cec5248ab314fe22348928a1112de133631687af111a285c4d388ad11620ba43f981991706264c5c08557099a14ca5c0cb810ba602946e04dcf85b20d1c3a8803507b63ab438dce831fce1a0c752837b16750f6e21e88bb1e2a11145ce4347877630ca16cd0611c6a373c5de83470e36013c82a8bbd068e0b6459b8b4316aa16cc7f142d9977a37541a3871b03ea3c6c1c68edf05b2394c57d42d983ea218445688af05b20f6c0d0846b066a3f9c0658fed0842107c3038683021629dc59e8b3b0b4a1e8439a89cc9fcf1a0c59f4fe395e62d7c58394a516b50d1e8308fe31b9e41841a38fe38d7a1d741dd921b1fce036c37c86f70436138426b8fef12623f8c0374fe78eba0eec90d84e72466442427885031fce39321a3d07720c2410c1a350778eba408606d86bd204141865de9040a0ab21743ae86bb22e94106462903486d31af41b480d922a21be2810d0550df12ef63ae90212082414482d9061177a00c2830c3cb1e35416e35e85cb0f8a415653086f722c21e62828c8bb206941066e790218eba02cc8108eb1017140863ae80b3203e07d45c7805ea03f1af42e587c5266e1bdc79184e109ae02343748596a02b1af43ae8da10f8a33e2807c34b10b1139e93392f086cf0d9c273500d8ae214822c6c0e30b193ff636193b69fcf1f1c8a889311fc703647714bcf9752275a53ac0d70bc100760d6801c92af0d0c365836701060dca2cbc7930f32165c2a4471b8e3616fc6dc8a7512ae2f3a7f0cdb700bd2f3e018871b0b7e36e40fa8fe1179e04c4947808128f2017a5e7c035179d3f866c9885b006a4a3a53ac621168600d4040885b0262470c9bd471b83ea368476f862110c200d404081310e3629d25dec0b903ea2ef445d8db9251d074634181d0977b02e46dc8bbd21060f1c7cdcc0d223936e60fa8e529b4348745038da126ae23126d0ca07013623141dd83c5009e0192094c75d09c638c409491789ac3186c9804d1f8f423c42576c08306dd25d61e38fcc8f13215c36386c50106540a0fac1f512ea2d7c05c8fe32672216c7cd868315da1e2485d8f7f0166439c02f4aed95da4ce47cd87e9023e338a576c1f51f364ce40188cd908b925d60fa803126723e6c2ae897503ea2bb44458db895db07d40188355267126ce1dd8a8092eb3e6c99c8975211a07d4018855c92eb222c99c885b1f3611ec30888c510fd07d699c885b1f363f9c0fa897529d23f3430f887f078e23124bad33910b63e6c4ba88850fda3f9c5ad85bf136607d44ba8d1f069e4f4c0408fe30ca62bb41e3908d296e358268fd33910b63e6c68f90ba936707d41e49339021e25d631081f49037) (ReplayFast.packedGroup 6 0x2afc55d873f075a405c54d43ad887a3d0471194bc816f037455786c303be1f1437b847b016e4bac7f78f5a84a7172c80f945d09d902de12481df01ba2abc05b88710d861f142e58a610f26200446340b78f8a172c361885b1c0a0eb482d8a6104a62e7c05b9060875b216c36187c50dee172c0598eb125ed094e3e285cb0d8629843c9880d206e216c36187c50dee140c39240dd83be0f7455f885b01ba2a8c129838d075e22143108a9284a7077c1ee8abf10b6037455183ad15761cec04a809308d202cc54f825308b2122a129c1df0d860254048897b12fa24e44fb825318a6443a234c1df07ba2afc42d80dd15460eb455d873b0d9e1b0c1248095012e2a6ca82893711ba24e4668897d13ea29f460d882b221e2a7c200879d0fd2170c453871f0f222eb493240dd9ace4af406e8f7f071a0f1c5538aab15362a4c19a932c87bb0e7c1d68abb0e76219a1d6c1df0492381455f873d056622f455183b110cd0ace36188010f7e1e4c3c88841107e3c4c1758567065209ce620844c83bf077c3a8839f157d077e0ef8751157d077e029805500e201cc03a80510e8e076e80c8dfc815313542f140798d7a54c203bd2f11db500ae36191b0804b009434f4009876e3162002c5470695000e0ef8cd11906103c4488003072a2a42001cc83249e103c448856501520af401580ff12d20cdc46a88ef11e6247c496894717f209242cb89a10006076c002800903b20f5c1ee8469028d00160548c83249e0af420788910aca03fc01588f3128e23bc49688d5123e25a419b82071b0a51cc058814700f206645c34003800601dc002820718463614a9741df990600bc927840f11221594054802b01fe0cdc7d986231e9a4d642cb89a1015200ac641924f081e22442b282bd01fe235448f802f12d20d3c1e98ecb0162051c78e89c283b702a4641924f057a103c4488565005603fc4648b8882db427430040a981fe05b4641840f1122493c2b28cd1066e0d7401481df0d9e05dc0ed87bb015225a44d084650ee6283a0edc337190625a446940a983be334419b840f06ba320c4488177249e1e740ed8dd9005e03fc4b485c5015209cc3d682b313d60f740cc8629028e247448280d1075a0ea45ac8b3516822bc435e8dcf19f109ce05485c502ee191c2b280c10052235448380d1075a419459a41df99a20cdc207835d190622440bb80291bb2077c2e280a91592320c2078891249e159407f8969066e240c483891911aa0acc4f583dd08d218a40a341df99a20cdc207835d190622440bb924f0aca00a46ec802f01fe26840ef83ad01862a2c5a586ad17b9077e19b8c83249e01fc3b68cd1081e0d746ec802f069e077ca148b4a83bf320c207889102ee493c2b2802901fe25a419b8c2109622354479891f120e251c13994730ca6189a0edc16d081e33446ec802f072a2d720b6c02f01fe25a46688c83081e222c19b834f07a6206492788911e763d943ce85650f5e077c2df816d0cae076c6ec835d005223544798907128e09cc1d683a925fa2d2c4a18af083b705b44b48c83081e3cec7b28891249e159407f8657005623cc4a38a650c5224bc19b89a126b2076a0b6c34f1a7229645c68c83249e1ebc20788911eca3cec4b4816c94b30f4c1a7888b190600bc40c924f0f3a1ebc0ef92fd16964e0c4a1c6bd10e5077e64180ff005e250c52a8b35220224fc48c8e8d14b2103c448924f12d2334419b9359175e077c1ae494394b2320c92787af1eca103c79d889112d22e349ac816d975e05b492f8a6503b236544a14baf8056320c92787af081e22442b28f651e7603fc4b4833711aa23cc2cb891f125e251c4d0820714ca02c40ec94748c4f320c746840f1122493c4b483370b8a03144d081470332189a5c6cc83081e224492785651eca3cec07f896919a20cdc6ec835d075a00a40bb88d511e6247c483894704e6077e2e280c51342189c233846903be5472313ca0f26f2189c0ef4a599906103c0178891249e15947b28f3b01fe25a466883370c463b1c32b8e19147a29cc46a88f311de241c4a39359119237641ae83ad04e52326641840f1122195c927856501fe25a419b88c914b12e1e1578a0e94cb103c19b83d924be0b841574a598b2e2682528cb2d0ca62ce2503ca8b14aa2e1a464c6290b72076492f4597857a4b9c0ed45378a6e2f6a27ac3c5119105761a78a5907262b1a017c15d005e165c07f89691906103c44583371e9a493c448879d0aca191c27a86cf140e07dc01582bd1d463f44479892f17f2092453282071fae07648139322940f13d4207802f19a237641c6809a89eb320c2078891249e15947a6815d103203fc4b4833700fe1db427a8a450f76234e23289ea89eb320c927807f0eda103c44885651e9a308c0ae802f0b2e03fc61084f514822c7447988d5128e241c469820314ca2b9a469c5bf12d2334420783371bb20d741c9827289eb320c927807f081e2244323802f19a20cdc27a90d706b913d6641924f081e22443238c210eda15947a680ff12d20cdc01581fd11e6251ca39813b22f618fa0aec0ff12d23344641840f249e22442b284f527b630846c2815d14a2308c33088f311aa251c48f8ecb08ca0e4c5078bff22760abc313c079028d13d627a888b005e36845a28e75171d13d6445802f11a622d45fc402f990600bc5038627006a)))) (q (q (q (ReplayFast.packedGroup 6 0xeb40f3900b09ae0d2c06e43ad802e2a6c69884e320962a9a0efc0ff157e0dc467740ff802e2a6c1b880b710ae014c03a805500e60144038800d1cee03fc6cd8abb1fd20eb207fcd9b0492410c027801715761cec557806505b1005e00b81df07620dc44334017816e0d0c54f805300ea0154039805100e2003473b801708aa2b0c07f8aa3117a40ac55d40ff801a02dc1a18a9f002e11545618469157e0ec41b880ff10d911a605c88bb155636b45514455816e0d0c54f800d08aa10740fa8b8e88ab0dc455f845519de2aea00bc017157e11a41d8837110d511a6a678abe88ab02dc124874d09cd0ec605b82490919005e1d880b710ae014c03a805500e60144038800d1cee092404a8097103207d400b8aa308d21154412848d8e56139a22ac0b706862a7c22a8e71152511a63ce879f0f422abc5618745101d005e3a8801686e311a41cf8abf071a3fc205bc371016e2afc029805500e201cc03a80511bfa1cf492140b7801a014c02a807100e601d402883711bfa02dc0fb8e77091a12c439d8abb1c0a2b0c5238e031c0a2b0c45f841d1546089454d44b180a601d402a807300a201c473b8095012e158c49b8939199227d491d8ac31c0a2aec0fa879f104912361c68ff108d30e74549437190be13dc12480b706e21aec3a387251f1a202481b437184920dc455f8d6105b10dc68e68aba816f014c03a805500e60144038800d1cee02dc54d8371157e11a456183ab091a2aba1d5c3ab04061cf42c28ce70ac512361b88abf016e2a6c1d58cef15761d0c69884e3090741245534469816e2a6c1b88abf295a2aec0edc3ab00a601d402a807300a201c487c81da875b01d4039807100aa01440298dfd2216339c88d437186e22b0c7028abb001a02dc54d805300ea0154039805100e239dc1d689f51226446c55787451a62381412484e305b10dc600680b71536014c03a805500e601440388e7702260894551854f001a014c03a805500e601440388e77012a025c55d81f5104e27d4489911b155e1aec5f1422588320e8c51d8c1a822701d4039807100aa01443ce8a470d76435205bc00d016e2afc089837106e60e341dd83c108022a8c5498c1b08d225f456189f7083a0eb455d4113816e2afc42d82251526044c301846909060eec7334483801a2b0c20e8abb075a27ec4708aa3075e00ba234c0b7157e003470280b308d22aec54f8aa3075a0ebc4fd88e108aa5322234c43d2335044e05b8abf001a044c1d683b19576381420e8ac2875b014c03a805500e601440388e77103207d41d64113844a2a4c0608091012627d446d839d02250eb604a8097104e443c3ce879f0e5640c45574225816e077e0988abe816f014c02a807100e601d402881df1bfa02dc6cb41df816e077c6cc8f9483bf1cac43240b7873e02dc1d68aa303be038ca5d41df90c203fe03a807300e2015402880532302357c6fe40b790c20254433872b0e7e1cf455d8aaf0d7646047ca86f9264e0ee43ce87cf22fe2a8c5619163153d00360ef800d016e03fc1128abf10ca0eb6302860b154e45bc549422590b630c207fc0ff044a2afa07fc73f01fd02de55180b7157e0ec467780ff80562aea05bcaa3016e003456186c3012a01d4039807100aa014404b8053083a2aec11280ff1bfa1ebc41589f319062e149358a9e81ff02dc561800d0492107407f4225816e2b0c006841d1576092439d8aaf01ff04c4529402f88be532200bc85b18e9003605b8ac3012a01d4039807100aa014404b8053005e2aec0068dfd0f5e1cec4158a9b005e2aec029805500e201cc03a8051001a37f439d89f512720e44885400d801a00bc55d8a9b10b652b455f400d81fe00bc55d8017016e2b0c0ef86c3012a025c11286f90fd21e740068aab104e27cc1d4cc831e21089600b81df0d861be40068f810f3503fe0ef86c3044a03fc3904225802e077c3618d0e81ff1b0c0ef82f10492548a017c017005e4174557402f805e2a6c1d681df0d8609246fd82f12a4500be4008a9b016e2b0c0ef86c300ea01cc038805500a2014c1ee8dfd075200bc07f8225044e37ec1d6c85b155a2afa07fc401012a024c49b88dd01fe25f454f8ed1174e114c2158aa30746120a1d4c05300aa01c4039807500a2077c1ee8dfd016e2b0c42a8e891bf62f9426082270696089454f8003126d00be029805500e201cc03a805103be0f746fe8801153602dc56186c3005e089c112893701fe2a7c1fe8be50f26217c75b81531f0108961018095012209341d183ab07522a8c55f8a2f152500be029805500e201cc03a805103be0f746fe82491bf6216c8168abe802f2a6c361824900ea01cc038805500a2014c53083ad1bfa08841128f5d03ce078c16880171c4a2aea00bc0b71586077c3618095012e1ebc39d94ad157e216c39089910fd22034412801713ea27cc8aa802f1546305c54f43ad83ee02dc5618a9b012a024c1d68aa308320e8c246897b12a649021eec7bd11650eb61248a611536077c1d683dd0aaa2aea1eeca9b049229841d680b71586077c3618095012e52b455f885b20163bc480481e70f3a1c844c887e9101a005c41389f3190600bc4478a9f0802305a1d6c6f511662aeca568abf10b61b0c12483ad173e403c06e43ad8d861e4c3cc880b1e4503765fc8a9e816f077c06e8aaf10e202dc55188bb117a) (ReplayFast.packedGroup 6 0x120e37d86ff10ae1b0435f87df01b20dca1d5c3b706e21d6c10c838e87470e140b58a67002e2a2c39587330e6e1cbc5438a6314f608641db8371071f24c43e88f5e870b05ac5338017151629bc1c28a8f07363ae453d838f0e561ccc39b8a8714c633143e7821910ae434c37f8a7309c21814741438f94de005c545839b057d0e1600b888b11850afe00b82b390ce2a2a0b5c01715160e540b541dd807600f439981dc82d7005c5458eb914f6437c43488672092297c301872b0e6e29cc531925509c635dc1d54055802e2dec54540178076005c53d816b00aa2a1c1bd8ce9151e277445d8965249a29ba02ac16b002e29ec70288bf14de2a3c01d803d00aa33ac4ee89652499015642e80390e62298ca158a5f0386117c02a416b802e29ec42e803b007a299c0b58a87117e29bc15987f715060afc675873114c6185463142bf807600e44ee8965057e0d1e1c58a6a857f0d0c42e8701218a216436482bf1cd229da15fc0351ec603b4041866921824a32159ce05151e1aa4380803b007a1c3c4eb8db7115e22b402f84530d021a0c53b80351dae39fc541416b802e29ec1bd87ef151e22ec0598a6f1b6e29aa00bc2b302d61c041a38017117e2a1c3f788ad0d0629dc6d08034802f299c531885d0e0200ec01e8a6f07460afc54387571462017c00b8cb9150632242aa8fd114c21af43cc84bd14d9005e5338a6f151e1c044eb8c83002d0afe01d8037007a1fbc39a82be868f0acc533816b14c600ec01b803d1c0a22ec5438a6f0fde1cd41d182bf8e1a2f546e542b385662a3c70288bb01662a1c537911f14d50ace42e8701056629dc01a8b7514be0afc43d8c8e857f217401d8039007a38c41c683bb14de117c1c489611bce2f244bd8cb921e22a0c72f805e85673c6c1dd81df9cd229ba0b5c16b22fa299a0b5c1eb151e1c040b58a73006a29dc32981df1cf229ba0efc1eb151e00e4509416b83d62a3c3af885d0072184471884f5071a281453783351426257420c864719a22ada0a5d0d3042e3af206ec00d0c9a3c44448862b0c5a0afc2ad816b0f7502de53d80371bea298a04ac6c10d7e0d1a049c7470d7613dc671851f0b22468a048c151017d01d639586f716c901ce150829902aa052c29e806e80a31efc70288bd00e22c144508c41117a1efc70285af00e62d2c0288af10ece47e2039c6bd24ad014610180511c0a22f47e98b3510322fb402585b3085a2c5c19b840111fe253c1c8835680e310f445040538ece48aa028c8bd1c0a351c35486ab16a62d643a687bf24560aca025cb3f1c0a2d02017c6631f7d009e006802720da012a006c051005e2afc0068a9700a60e341df83c915362a4c0388ac3017600d40488aaa80e3003454b802f157e014c1df8a9b066a0f24549838d00e22a8c20c80dd12f625e44a98c8306b235340608aa7232e39f2038c00d152e00bc6378abe80ab0e3c1c2405180a2014e0068a97005e31b455f4051801a2a5c0178abf012a024c1c683bf078a2a6c551845f066a122c8d5897a805f00bc241805300aa01c4039807500a2077c6fe848d0e5e2acc27b872b0c1e03ec05b448d805e219a0efc02f03be21a2240c7e9217d077e0ef8ab309022a4c22ac4f71bf1077e22a81df157512063018455157600bc03a807300e2015402880530c122a9c9808b7b157911560068a970eb601d4039807100aa01440298455154e183c63c84e31daa49dc98085e31cee1b0435f8abd28de1fdc66744698c1e138c79e4455805e412205bca930c1602da1d8c75b0f9e47e41d88571113d0ec662088a0875b388c2f284e509ba45a424043ab8d820d1a112c32704490dc63b0821906da215c126cd1725e108961e18daa83bf00bc5bd41db8ec249da089c14f00dd02de434802f872a0e841cd8a9b15262a8c41c800d805e2afc1cf807100e6014c03a805100aa003455e802f21d22afa048c09101262a9c2d986490c0e1322017c00d005e2b0c7028249016e2abc16c861b12ee405455580ff8d063ab205bc07100e6014c03a805100aa003455e802f1586381455d87ef0e6a443c4fa89d91bd5025e79c8ee6805f025c49c80b7005e2aec038807300a601d40288055001a2af41bd8f1b155d02de038807300a601d40288055001a2af40178abb0e6a0254048838d295d025e0178abb00e201cc029807500a201540068abd0e6a025404b80b681bb106460d40b793ea464a017c02f1b362a8a017c397005e01c4039805300ea014402a800d157a0254048897b127202dc3988aaf01ba07dc118824c81bb01c4039805300ea014402a800d157a3f446b78e76816f24e4038807300a601d40288055001a2af404a8091295d005e6a786471a4e00d46ea400d80ea01cc038805500a2014c0068e77016e0ccc1b880171536037455180ff157e076c7028ac30832089460d811312f607dc7ac41db801a03fc55f8abb03ea076c56180b91ca62aaa0edc00d01ba2a8c00b8a9b00a601d402a807300a201c473b87a1044903fe06e8017049203fc55d873f213503fe00b8249016e03fc3a18a311bb62a7a07fc017153602dc029807500aa01cc0288071001a39dc12481da81bb005c54d80b700a601d402a807300a201c40068e77049203fc55f81df157603740edcdfd07562b0c0ed822183ce088206ec1df1576005c54d80ff157e02dc42b82490e86)) (q (ReplayFast.packedGroup 6 0x133630b8123022a14942ff88532966112ca26429b8392132414d8499902e008c2d6849885370d0c21383b908de483c77f8291053e0a6ca53836f01da16bc0918dd3263d13261a1842709de13cc011846f241e3bfc14d80ec856704ac8b78861059a391c15984998c2e50b42fd800b0236149a159c3b9007a04ac43082b3059a185c73581cb097e13dc277800b2a163f6c1b78067126217f427088532732362c37b42cd902e1a040958861118245bc1dc82cd0932109c1a19090893351846fc89c31d090b36095886111820ee427b84ef25e20b34a3042b390c245bc30b84bf0772048c08a85c700160acc4e384ef0747035418bd21b2a150b3621390908567171c00586170bf6391c2778bc501aa486c71b412b8c2e00f425f83b910c210f41668bed0256072c18b8123022a171c00583a31cd60db4159950a8747185c4e384ef0be23db406a431797da10f44458375011e34841598f6d25e239ac7d08fe5173e0992095cbed1116185c25f83b910c204ac6908e6b04ca0c5c338848282572fb421e8617097e0ee443080df062e39ac1b682b30256229c241863d05a23002095c43d0772185c735836d097e037c1598fa117da04ac5d688970592083c25180d508a613bc5cf942d0e2d0c5e5f6843d11160ee4132881709062e4c1c28bad0c6a0c5c9f184a2859b10f48b784bf074612c4166843d0c2e12fc1dc88611a420db40918115099202342798e4b206e3ec42c7859d0a421bcc3b584991f85132616683b91a42045421e836d039212fc30b803d0d2217ec27b84ef01aa084ca8542cd89da0ee425f812b087a185c44b84830992215c42a834325e239ac27785ff01fa1a447c593730aee135c25182cd0fc1132625f83b90256225c241843d007a2184690836d01be0b4464a92cd0aba2a742bb85730992542c27b84cd1f8513b625f916f087a0ee443088a7096234841b680df0cf201b42b885750ad61324276855b0abb07a406a86bf043d156e01e88610a0701d443344ed887a185c25f83b90932024c27b885f153a3e843948799099b46f45e684a28993185c04684f3206e147c29081171c961674264821f0ed607a47e144c9842643847c580d48963185c42b885506860d149788e6b09de1a042ff80fd0d222ad4a34412b887a0bbc09585bc893703541b7448d85d635aa241c43d0fd63d047de43a3917a422c7de8b9c871f3294251438588de3bfc17584a2807b0e7c01e432b841e0352159cc95275105ae00680170ca616cc3d79125111a28444b78db3099902a6978861d015100f630b803d097e0d0c57089c30d0239aa095c4ad059a0bba054c0e3015100f625f916f15ca18140b5812b007a0acc432872b07720afe363885f09ee344439242b3897e2ba46ce8aea82d700f41dc836f01aa12fc095816b15d61b1427888650e56217c867416b9b3a2ba2095c4bf007a0ee41b6836f0426086c06a92cd0d7e4c9c577886516e21cac5758d43105a04ac504403d807a015649884bf084e2b8421d80550fbe454488a8aee80ab219439584e11c9a2bac5b88aef0b5e42e424d403d897e0ee457488650e724a5c57790c9006f171c7999502802f00dc545832b14de005c01e839f0742015201ec017006e0acc5454017802e298c01b8a8b10d2182c15f8a5e802f00f401b8a8b0e7a29ec0b5801714fe0d1e35d87471da90cae195816b006e2a2c00b8a7f16e6357c8998a7a8657298c15f8a5f006e3744545416b94e600dc545816b14be182448042bf802e00e453f416b802e29fc0b5803914c50ace1ca8a6682d700dc54582b314e605ac6f08a5e82d7005c53f8037151605ac39e845514f50ace01b839f151505ae01b8a8b073e00f601b82b280731d5427b861701f500de00b8a7f212e005c53f8037007230bc53b4039807a00de01b8a8f002e29fc01c816b150e22fc20e8a6f14ce39a453b82bf14c6055c60f8ee0857f22fc00b8a7f083a1d2c1248c331afe0f2a0b5c819002e29fc0b58a6f03bf1d440eed0430ab905ae40c80b788f6231201ec8bb03bd00ee22f8ca8806f005c9b38a7e802f00f400b803702d629ec398924914c500de01e8017006e1aa481a8a7a806f528c4ee893d02d600dc05b8037294627744b2803d002e332c1c68a04806f00f400b924914ce528c4ee8a63002e00f48c28a5f12ca24f401d803700720e741c3838904a20cf40fb805f1e06117c537416b807a005c81a403d951600f45438b7b072a0e6c1cf83a114ce29bc02aca63097e297a01ec05514be0e8401e4055807a0e541cd839f14ce29bc25f8a62807b00f48748a62807b00ec75c8a7b00721d6c01e83890d5e117c02a8a66807b00f401d8eb914f625845e48cb910d22a0c30287bd0d7a33e45394055875629ba00bc03b0072005c545816b14ce0e1415f832b14f6077402a89dd12ca0e7c5318eeb068d0cae15f838502d6299c00b8a8b1b3a37cc305832a857f0e8c1c2816b14ce005c54582bf14f638446ef832b94e645bc52f42bf802e2a2c1c28a87074605ac5338483057e086c246838f09ae138427192f100de4b3419590cd1b190e3e0b58a67057e084c10d838507560e8c00b838f151512360b58a67057e084c10d838507560e8c00b8a8b126213841c7cba51c2229ca15fc38502d6299c1c782be89071d6454342bf82d6299c1d1848309ae4bc41b6838d057d) (ReplayFast.packedGroup 6 0x456c29f8e0f07b601ba115c4db04562e7c0f982992519136e26e86bf004210dc108815901120f941a184db054a05f226dce990dc2136a152c02101124a34152816f0bca396429d92ab03164ac4228443782b2022442e9361086e4a340be816f036a14cc2f286a30a76151c03782a503163962351d36114da34fa299c4dd14da4c8a21bc85d02b210dc26e834b14da4fac8ad443790ba4d840ac843722b6215c1a18e990ebe136e37286fd05a6341221bc1b50eba10da108c159036a05f426d8211086e002c0da815902fa136ca7e821182b206d40be81b10dde4fac26e822b0696084405f44db82b206d431f817d0bba28b421bc08b1d3250d435f906e83d30f4c3518433086a216c0f4889b043a1b8443d86a31132226c95585330dee399426d80ec83d32c5c42d81e9086e10d451685f690f71af435d86bf03d22d645a980ed0fee51da42dc6a311362264a2b86bd0d761afc360800b01da399437f47ad8f5a1eac177464fa92227ca319c6330c5e16e4327832a90933ee4a018af09073084c8a2482b97522572412cda105b1203e7d08792901b320c4c08e288f771d747f9416b82d62d12356c9b5142e18b431589c30d591dce24c82ee82472944091411b82362d1213ecaeb06f62ba2006c00d140d005e00b827c8ed7005c00688ec82eb00340ba4745801a005c7a542dd801a005c16e424f802e093a39dc00d002e34ea394c017001a2a82385c017001a257a2c1c017001a160a379c00d002e340a366c0171ed51ad600b800d230d027600b800d01390de600b800d06f11ab600686cc8caf005c00690a0860f003400b83068c77005c0068faa8c53005c006897e81eb005c07a4423801a108a20ac017001a1052313c00d002e30a2310c00d002e362215cc00d002e0ae2304c017001a473a2f8c00d2525171e0068bc68b73005c2dc4201802e003410045c5802e003452d45a5802e42c22cbc01720651646006904c8507003400b82828b0b005c83a4567801a005c83942e7802e00341734563801a005c7ef455b802e24922a8c0170b49147e00b8fd48a07005c0068fc4801f005c00744ed802e2332266c01711a1132600b88ca8963005c0068b828937005c00688fa8933003400b88f68877005c00688d6871f005c00688f080f7005c006807a870b003446a405b801a016a195c00d11dd0c5e00688ce85df003447542cd801a2e6a159c0170d690a6e00b800d1a9504ae6ae8bd68247003400b8afd29da291458f8ae90e162d3208dcaff15d63c645aa4117884e305a06fc33d162d024e3aa86c30c75023e36286c723b501561db8370807b00f4433808f126212fc01e916f02560a6c21d80df09c219dc30b872b00aa16bc3ef8555264e147c2bd86bf09e6154202ac617097e00f48b7808f1262037c270809316da181402a873f0e6e2d4206fc0df10ce41246c840dfaa161d341d1408f8772037c04784ef0245023e1dc80df193e0dd404786170bfe045c08d8123a5e20db208dc4d30a42159c6fb40df811e01b401e84bf0772218406f821f08aa138408a84ef0d7e1314993856d0a050456978849a81bf084c01e84bf07723db442f950a811f0a6c30b83b90566045417780df03921a447d8811b0246023c2ff40df85de045414d861707720b3409985ff01be215464f806f05920b0c10784a3099206d40af83170d210b36177811505360acc095916f0cee185c25f83b901fa1a447d8858f0b3a045c28f8375065601bc16681912436135c84e432b87720dd414d8069059249c416188950946210c258831787fa4dca177c1150c2e00f425f83b91cd650b41b692cd0436542a08ac29b056604ac30b803d097e0ee443084f709de13cc18b82ef039601bc08a85fd011e0cac64f4115822a019c107837485df0ee4177431787721a442f981c9036a04cc25384a301be25c446042cd9796087a15fc8950bfd0ace395803d10cd0a6e30b886105360c5c159800b2a0e0b34a1642b38c2e04ac14d82b312620c5c24c83b9057e13242668023070a0e3c735438587720a6c15989310c2e04ac18b8499057e13242668023070a45bc276838f8d020b3418f838e89db126449883b906de4b349be9230899b185c8b7868d1cd638d496642bf856624c401e84bf07720d1490d82bf2a15126607e868f0bf50c5e30b803d097e0ee443084cc85df0c5c26442b3853604ac4308617007a12fc1dc806d0566230416682ef084e1264266c4f709de542c264800b2435132606a80670265126603585fb27de3f1c92e42b380da185c1dc88612a0e16bc159842706862ee41c284c9102e147c2ba94b8856712fc430950705660e8e30b90c909ee287c99a86c700cd0ace2d788612a0e185c01e84bf07720acc09983a30a3e13bc5c0950a874701ac7e385690aea190a159c8612a0e542c036806b0fbe4c9c270855d0dfd0a6e0958861007a12fc1dc82b32a0e126427b84ef074613bc97883b927e207242798023063e13bc97888612a0e0a6c0e58617097e0ee42d784cd09da1a042fe811b178a15a42ba93d089db0dbc24e8d1b1e6d13362798023063e13bc9788853011e17c49938a85093a42948f4863e8933541c14d81c90c2e0ee424c831f099a16bc293851f0236048c2bb85ff1092127404744cd8396185c8b783b9126219fc03784cd06ea023c10785ff02363f1c0338fa30a49))) (q (q (ReplayFast.packedGroup 6 0x43c58e870b072e2bec183815b16761aa4398828d1af2319ca4987fd0c510c1e2df80b7045d043e5a183611672366c59f837b021d098e3989047049d043e0ef8b3a816f1a6442e80b70ea6381430a8c6d09ee4cd4985942d0366098c348859d25b502de59d869910ba50ac56886e1163a2184025810f165609241b08b3914821fbc05b89d113a630fc48a8c451b6e105402f80b315f502de430869900961fbc0878b2b10ba50ac56886e1163a02dc1b08b39049229041838afb01663f82183c7ef0c0e196432e872d0c761ec418382ef0b461a54458858708c61262370c69910ba0f146254699821e375405b410f90ba229442e810f19862bea087c0b70c8e290405d86111cfa2d0c060810f1676207c59f88bf0d31043e520810f078a1a6604e8b1c816f217434c8b2b114a1b8457d8699165602dc7028765117e2d0c58e84191a9e287447083c915a2303447c43c990ba0f247e640b78d322cac05b80bb168502de34c8b2b016e2c741e2875e816f222c05b481f86c20dec59c475f90ba218471d8cfe8dc3217434c8cc316551a6634c8efb15a11a6634c917d15f51a66303885d0ed21a645a186e1078a359a370cb1d074a218434c8b4300960d8459c8249148218ec0e18c0d12f626fc352881f115d1a6606586990b9e213c636838d078a3fb420c8b1c8d3321744d38a170d32295c6a78b1c8d330d8459c8e81167d0d861b08b1d18de40d41b08b1d0d3222fc16c46258982189234cd03506c22c7445d88bf1b410d8623d885d14821b845a1885b167e30341b08beb15f61ca445782270fd248b21b0c85b167e1d5c1b0875f15ce1b845a18b3b07021a6242dc47b206a1b8440c88c48f7711ec94743618f7635843dd86e10ebe2b9c5a18b3b06c21a6634c8afa9043298489e469988f6290460682310e510d8659d847b206a1b84462875710ba3034640869910ae4bc41b091f28d33217434c47bb88f640d437088c515a22d0c5958dd521ba2bec0ad8b3b0dc22d0c86e8afb0ebe2b9c1d78a3300be0d0c23d885d181a1a6688c86988ebf1b845a1885d148250ac3af8afb013a030483c8a348ebf1d7c1df8c328dc311ec37081eb1c0a4184377ce231a4d1b8623d81eb1c0a04a48304699997e2cf2333c4652239189627c93ac86cb2d040258f0d192215e41b284530c4a193e7738b3c8c4b3244786857906ca11bc238802308a61e740598afb085a21743dd92bd1ea62ce445c818315ce142c4ad824116761b0c405918a8adf15bc1a545e9868647122ecc39d1769175e62093468b3342d47308c190e9a201c8e0458d931a126a2bfc9c31b923a3a2acc59908f914ce30f83c10b19144642e861b184e02a4488450f9cb21a42094c0bb1c0a0194094804e82971d840a545098ec22f0c0a5c469192a052a21bc06d181d0f961a285e887b70ef498743c7810617821b1c8bb07950b2e44b849f17250b0645382d51d790a969b69302825304a4032426f8d021a0c6de8b4084cf138c2bc857104de434a132c0e514064ecc03742438eb2434a108c4e30d7a21cc02241a183663512000c733000205e63f7857f1159000639987ef1b6600044f189f310ca1a6441040018e66084461281a10876266425887ef1f0a50440008a1713b2358c1bb88668003223c4468179056215643128317000214c2108c6b10fde3b9c16d82e10c9e4e9a105c1f5086d06a635f86c101a902b61ca83350ffa1ffc50b8de710ce437c33387050e06126c3578921121602b407b417d94921fdc526416f8416002208ccd9d04c1002e044815907b600840d4800b06860f940da81b10c7e05f4a7d8669218217642fd400b83520f6c01081590016222c33580b902de18fc732853b04ca0a9495587d7114d002e04481590352002c40b94fb2591002e0d4811904220f6c01081590112230c40b863f02fa53ec3238b670486215442f933b00160b2c1fe8f4f0582099a165c1a9042204640ac8089102e53ec31f86470486217c005933b16ce05f446182cb05a6099e4208b6510ce4e82121c089102e316c2fc80f101fa180c9908b61164e2c146ff8e9a83530f6c44185470d9205bc9468299283e0b4c72c412d90aa215c2788f8c82330f6c0108159011211c428883e510aa04b4a7d8267023104865ac8395160104662388de302b204b431f86691fee05f416085110116191472a842907b600840db84a30232183c1214119824204642f1412d8a2211c46f183db004205640d4836302de399429d85e50bbe0a949588ff700d20b046cf812d09450d8e1ed80210a2206a4238815901120f9442a88571bc60844335928d0cda19a431a82ab08523fdc16382c11c56128c1e38363248a39ec7ce43c78bae21f426288c129e6143c284933b10850d8e0d484a3036602241e3836311821d3462e43639f7622fc1b143c7871a14cc1e38f9c8a6711ec46088191f3a3434a858b4b16a62c1400b8af08a2311c41ed81590a8e05bc931928d05323fda26dc07f11190f6e26d815907b605f414c863f0696456c2388ebb1b6214444298e130f2514460ac83db0c7e0d2c0be915b09b606c486280bf0bb217f21edc4db069606d40d989cf07b605ba26dc08b0d1e41ba21bc51116b108ae5b08d85169508460ac808b086e0844115834b0d46456c1ff8853251a05f40b781b307b6152c69f856d03ca515a1edc15907f2) (ReplayFast.packedGroup 6 0x12c341885d1f0e1a0c1a18cbf053900be30a8057023e006c2df80350096222c01780c91b36048a064c85d1d5239a458f402f80ae047c30a801b0b7e00d4025885d005e32ec7348b20805f015c08f810b0c2a006c2df803500961a0c2d9865b10ba1aa40ae834f1d5239a451c8acd15c61ab4303828d134e00bc2e780f501920caa0aec6a900ae047c00d85bf006a012c6cd84f51c15042e00d8763103216fc01a804b111628bc1c0811b02461aa434185b31162418c08581ab1d8d042e3548419083e2b8c19a839104062684127401b8b7e00d402586831116218416c822f2292006c018827d19be29240b5401b91160cd434185b30cb64cbc0ae86070196355ca6e810b003632bc7f68c350da20af421089bd03a62d2208fc75100ae16fc08f84e8821f1fa47294057880a16fc087808100961a0c181826d0ed2015c61b86e280af1a0c30a88b11112311ca4f86a900ae13d62d9865b1cd248fc56644058b7e043c040804b0b660c0c1a7826d0cb621744458039062a00ac7348a5714f24202087c26d111616fc27a8683080a043a27ac615091e22247c3448f862a5182181c26d0b7e0c0c202c0350d12055a181c769186e012c8be8e0a84db16fc42e8d930606206452b826d080a0054734804a880b217452b917d15ed09b636785bf0cb6005402585b30d0639a4566826d1472181c06589a3134e0cd4657896f142e5374456876f01b90c0e44590411116185425d424586e23914270893083a70ba43664185830a074a0cfc2450606067a122ce09091e153c0cfc405033e00d47528dd5166e012c2d98245169a2d54354848f09ea537456e88b1145e238a27ac335080b1854247876310ba2c1c75483810809123e0cf8315006a35b218ac1df091d05560aa83f8833f0c5427a885d0c3617240cf45a38c120bba22ec5810932266a18ac31508ba1d4c45a445d862a13d422e457f87ca020a18ac3151ad915f61e2885d0c3633fa18ac85d0c360c544528769106d0c56122861b169a2d7c5aa872d20b22bcc18a8b0709f31aa45e78da6862b2bcc122861b169a2d7c5aa872d0d52416427a8add10ba13e47bc819f073a08c46d389dd12ca3fd458c83431ee6020c18a44f98c3613d442e934f0d0243d227ac85d28562bcc30f8245169a217427c8b55046213d47e488bf16be33a44eb8d6d16ea2ea458344f589f213d43b1949a89f31d4427acaf30c3e09145a6885d12ea3f34471838d07822c1c27a8d7f16a913d619a882b176910160cf8611006a101200ac75d002a1aec46f42458eba185425d819f048a13b6271809524a9091642e916b2856185425d8b2914622c6404082448977217465d84f51049127e2a4879688c71cb44eb89f319da3c142be84ed1ff10bce1799522869b1afc25e86f6868b0d146be42cb928212c2138c39b164904ce21e8fd3257a32141a1800502664d1475e829917e21a2c24884391a4104ce1a18fd30f8a2e4c3e58fa701ca3b6c2488bfd1f42489a002c66b0fd6054c8b28005177d010e7e9861305964af40219345085a3af4339866b061a0a64138834b01ae019c1fb8495092204ca138c61309aa13bc36484bb22f24c6428782710a41010e309846300862c545868683093e0d3442f84f8893f3f4c30982cb0afe038406b830d093d15fe3098043161a1a0c7e982cb0bc20c340338c1909f3337c58844bb89f23b72231c3d3008628c41e1804d082a2e4c24f830d08c61b2409ac0d700ce04d224fc7eb226e3102231c673061a4c642319179026a1354033446381ae13bc8ee441581c20cba021c66b008630443f5853f18810d9e730885f09ee1a3c7e541c7887a071c45342ed8cea33d20b1c6731d7a19ac955816305d90d9627180951c910c363398ebd0cd60a5c18643618ece16bc294432f8786344a187c24723ce20143c941ab9052285a0d1c04d077a438c5444137834606ac09b42c18b1a13aa0adc8a11d922e7205bc203066a0e441ab8a2319a21ee4127404b816e0b0402f8a3102b62cfc42e804b15a20f04527404b86c22ce4430815b00962d0c59f841d16760b0402f80b715ce29041878b1d1bba46bc6bc83af14661a14343865f0cc21dca187c15b167e043c595830790ba1722160c15b167e043c595885d0b9221840ad804b16860b0457d8b1d06c22ce405b8ae71482303439d42c1821e2cac430815b00962d0c58e8361167e107459d82c1167a02dc42e861b16ae0f041b342c18fee1eea0adc10f16560d8459c881902b62d0c1bd8b3b05820be64628cfa85830d8459c815b16860dec59d881903bd08863f984b082b7043c595885d10c2088445d815b00be0b0471d8cd2858302dc5184221816e2b9c58e83971f360d8422f8ee7167a1b0c1878819021e2cac1838ebd0f9a0d9495c848515a2100409882f90b860a648dc8f57065e0884160436588be02dc573839712f6379c45787e90afe170c02f4307816e2b9c58e83971f36117c7738b3d0d86043c595885d060e25ec6f388b10d02482c73e857f259212ec85b805e860f2c7405b8ae71dce2cf4187810f16564ae42428ad10802187c24f87ea821f043c1b280b300be1194430804b0c9e043c1b280b300be1194430804b060e199a1b2c861021e012c05b82f902b630347cd8ee7167a0c1e3618b6282b7218445d8364821f2d0c2df8dd506c22ce405b8ae71482)) (q (ReplayFast.packedGroup 6 0x44e19182d4815b17941d684e50dea52fa025c3171bd900be0258b410a5a2c740178afb022602b46ac411380962d042968279163902b60258b410c162b440178afb02262d0c34c852d163a0e9c6a788670caa2b9c01c876f015a2cea3b7c52d251d197e3658f3e822700bc0898afa8a4b36940788f088227012c5a0852d163a0e9c82490df10ce2cac568865515ce00e4284865e805f00bc568852d163a012c6e88b40814f029c857402f80962d042968b1d005e47fc595402f805e2c341a19313261a15d4218872d15ce1954089402f80962d042968b1d073614945a1852d163a012c5a0802f15f61dbc302860b16562b44314931315ce388c6af8b388edf012c4348b408ecb388c5e146938d263772292c52d163a11640258b410a4a1d7e2048757a3ee22c23a9c60f21a11cb607193b88e531afc92d46e19cc6225c370470d914e1b864d282991d791a660258b410a5a2c745528b2a8a5b012c5a085250d322cec29686e08dcf217c38f452d8a5a1a0434c8feb167514b60898b390dce022c0258699167614b457d8b410e561cf474a8ae704461c32373c04b0d322cec2968afb16821b9c59c81130e7a2b9c01c870da1be2b42384c3170ddf3d1c25846e78d22167434c8b3b011a217c95746e190d2012c5a086051cc22caa359c7090e1a1acc275458d8b1a12e2368c14b14611ab607e951500cd1a663568b2b009614945a088690c06182c56881130d321cbc59c84e301291b3630e82a68d5b012c5a08525209114b60258b410a4a14b44344593884e0d0c1b9836f076e087a0b6c6cb0d921e3c2ca859302da42b2296c04b1682182c296444d887a11320b1c67502c51a66292804b168221a443386030e561cbc92a8b388d2b03041f342a79e920a9a0b5c76102d51a2e7a483c68d130cf42048eaf1f5a0f5c11393ec802710643948335002514e617e81b50b3a008a089c5250096219c5a04073853e0a6403980230a723d0c089466788de1f9a32fcb390e5e2cea32ac04b16821cdc39e8b3b068e2ce2328c14f07f1193e3db8316848b0edc122463b992e0f1a292c04b0a4a2d02314c4bf034718740d19312857b086415e8b768b8724cc24d41d783ae0cfc1c1454f877a1d84a8943598ec231e2017c04b16820f4c23d92891b6e100c1d38ddd195600bc243854f10d100be201833712f625e44a9896906b20f5c9e382e3033602940b4802e8a9f1a6c2a7455f92920c422a7cddd161914b601e8ad08a4b0e541d0839b15f62b4401e8b1c825f0f0c069812e8a3f0d24a4a45178036067a167cfdd059e0ff2126c3b70499143636091e289eb08343a49140854f177c2f084df23ea01ba002ce630cd600141a582a689770c9c4008e8b1db604b403b41a7864e129462a922b034e385224bd2f1103900fe32a803e88b7013c42e875d14e2186c27184bb0a4a0f2c2778c9b262d019670286ef00c90d8e24683fa83e72a041b18cfa800b19ac002889903e50f263b283c888af26fc50b8ec10d3a2234448851f0abe17c221fcb6112022b721b2c61d06c9101681f8d5486ff2cd42d989fe807f26d450b803e846b08d422d8382849b0864126927a8607135c97842bd83524c5213cc39b0d263282136c21d21a508be2d3871083a714b4328862a83570f0c7614071917a01c20c4d3390356074c0c4919c83a7062499c87e9087a3104216913f0ae24e3c9d5832717f106ae0e987f70355074e99c843f1c0a436445e822f253a074c620806f11521f3c9b18aad1f7a2bfa0e9d339117a074a117d339117a1fa411741aba67222f43f481ab253a08be19383c3295231043ea805283574ce470290d9117a09240d581d38faa22a421e842d227e2fe49c741ab849210fc45e8c4100de22a43e79363155a3ef45804189a67233d43388e0521b20bb43e7936303561fdc59d8683031236c43eb88bd13864e3c75a8ca503e106ae5a78d511661005e00b801b035600d422b41ab911621743b4887f118a0d3c1968123111621743b4887f118a0cb40f6834b03a6114c074847502ba315c87a416b842e434a0aec0230d2217f421285db0bc2178c601920e824707b41a5885d0ed221fc4628497218a074c7bb80e908ea008c3f8831d053e08bc3b4885d250e236413c88430a1a145ca2885e2802f0d3c00d885d11162c6c59081230c361d8c00b942b03da0cb40b586471fae05745d885e1142a4314a2891f5102e140475b92d4802f0d3c00d8b1b0c36048c3b18b2103562c7c5718731002d05ae1a7801b1636186c3b181ab066a222c42e8b57071a0f2c0f6832d069605ac86281d308a603a423a8ffb0046320c14f8891080208be78a920f0a1e42742fe41d3937217842f18fe30aea19f40c18bc082d70cd400d8b1b069e2c8c0b584da8357138c3738ed482d721746418ffb1dfa3c04229868100963f8c50a415d8c8e40147eb401796422fe402f8ae30246206400d8b1b069e05740b58b1f016e107c00b416b90ba1d5c401415d95c62c84118839110ba2c8c4a28e9f0d0227742fe89650625005e1c880168247222c00d8b1b1b420dfa08fc45f0e51042e2668994803f007c03340f584062eea064c33508be385a02bc01d07f900be0a3891b0961006e02b811f00361d8c2df803500961a0c4458615005e12ec064838120420a72064c88b0c2a00bc25d8f1b00ae0f2c08f85bf006a) (ReplayFast.packedGroup 6 0x3814040800501ce02dc45d842d177a056a05bc0e701b6006c0cf80b31c0a020401785b3000a02dc57b8b23164a2b8c19a8e43177a2c7a073c0db0036067c0f580db0036067c92880050166020401785b310ba02dc57b8b2302462c7c19a942b0d56537456640b781b6006c0cf8e05016d036e00e815c816f00140fa8c66813322b4a0a89130ed5007684b8751117e0772002c005010200bc073819f003628f40d6847b04be2b9404c80db165a007457c8879066a0e4463480b70842107c1278cc9190640444438d6500b6262206dc0990e02039c0cf801b000a06b412f885d0d7a036c08787e90fde1e4c32f8b33053236ec10e8fd0821f039c0cf801b000a020476f4099800a0204073819f00363cb466a800501ce067c00d8b2f035a097c04c808904821b0c0028081005e2174807810f25dd02663618005010221743a880990d860a7c8dc8f8109f50076073819f003600140d6825f01020d0c2138f031dc63e8485683f7022e3d540bf815f003a035215fc6f3096106b6073819f003600140aecb1b010203a6734802e81cf001407380e91e1a381442e815d057e229c45c81ac857f05740748f0d1c0a217415f900f0d861b8a15fd2ab10ba1b2429e8dbf10b106b637188ad0d8646e43f4900f04824bba0aec00501021a0c01741238c922c6a074c0e710ba239c5c981ad10b22e4c091851d0306239c70280e90f020fec17e82f50f02001404088150a1e17b2074c34b01ce239c00281230a3a22e45c98183029e06b442e92ef01d1053e179930707f503a61a584ef1c0a0014040885d02ba03a472e814e81d31a44074415d9c0a0014040834b01ce239c5c981ad0a861e6c1f6814fa4120572091c0e711ce2e4c0d68005057e0d2c1f4814f011a048a1f4c2bf000a020445d88e71c0a1e0417a850f0bda057217ac08b0b3a166c07442bf81ce239c5c98e57035b215c32a414f81ce001442e814f053e403c091c8bb1c0a02040ae84fd0245057677c802e82472174091414f800a0204473885d2552143c3cd84c110b2053c97f83fa829f217472e80e88247472c38f40e990ba17e471c86191a890016074800510ba4314091815d029e0afa0aec61107dd048e17a885d218a03a4002812300de14e40ae81ad057f0d2c3c5900e835b2174091806f1ee6136429e81ac82bb02d47b986c90a7a0fca091c2f510ba431430880050532048c2ef8e7d02ba215c1a584bd283d048e42e80050c220bd415f8435053201b4091915b06962e7c33e412390ba001430882f5057e10d414c806d218a0fa4091867c857f0a641fb83fb10ae0d2ca0f8b9f09820afa17ac85d01d21df43bf8859201e13540d6c4ef0add03a60748299035a215c1a5861105ea0f8c03783ef89aa3cf21f1c57909850bd63c88b7d0a7a3cf403741ad800a3ea40748299035a186c15341ad90ba00147d480e905323af40cf81ad07f2063c0378647080221643618cbf1ee614e4060822d01ae28841839149265e0cd4a9341ad81d221740028fa91ee60a640a780b500de06b42ba861b0bc506b642e80051f523dcc05a8e7c81d300147d4885d01d2048c42b93e90695048e7b980ed07fd03a60028fa910ba03a4091815d9ee602d41ff4123824603a4002885706860d2c3cd84bd0bbe187c6cf8fdd1a11048e074800523d6048c0ae8b930cf905767d489a50f2610c495592b110ae1b2405a8a2081d339f407481238af215ac3cb40e9800a39f48f5885d00de03a4807926903de2b0433e85e481d30014037885717e219f473e400590ba00141f783f1035a3dcc07380ed016a053c0918c5f1cfa05745c9867301d2127a0aec123000a0fc442e83ef1ee6039c07680b5029e06b462f815d033e21643618cbf0e3644c20aeceb70f2e03a42a48f230ad61792091c85d000a0fbc0738f7301da053c05a92bd1cfa14e433e40e790ba4312002c00501ce142c15086cb005e048c215810f174d048e073800505421b2c01080e91c264aa2073c00510ba1e140738f730d920fb423a8c5f0f3613042a186912591039e1a5885d201e048c3c783fd01ce398c955889b0ad2482a091ce1310ba403c1a5878501d2039c8a58ebd0246008c0d892a123ea2e4c3f583e30f2d048e17a920f11ce1e5a073c78501d221741a58123000a039c308847502b9039e1a580d70ede02fc21b81b108a2039a3c2c7850cce0014017885d1ee61b242a183ed021e1e6a3c2c005257a114c42e8a6d201e1b0c2e4871b116114e6308924a824721741a18f730246109c1168ee2824721741a18f73218a2e5c72f822d017e06c40918c5f0a720a641f191d88a7342b43cb927d0861048e3c790ad086215ac2b485e4800b002c0918477000a0bd485684310a7e498a091c667283a1514334928d0c8a4ac414c853907fa215c534400590ba4314005847718be1e143218547201e1dbc361885d218a001430881228f0b21748628005251a1c5480792c50d8636c47da86350c223304033812382460f2c5ab4451831e11423b7c61f14e9147e365851e8deb1cc44fc46999ea201ba32ac6c90f0a053c1fe452d803616cc324895115aa067c7028b5110ba2d14889942b15d5015e02b83f6881721746d440d181a20d720f4c6810d0600bc0f4885d0172102c65f41e98d0207a445387a30c7d0eb602f8b16874f280c05642d59d7a0a9a13ccf2724d9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x326415a86c901d9007621782912159006e98685750e5a46fc877843124e9005671188a2800b00d400a800500be217400d801d05b236ec518401d9cf2005200dc035002a001402f885d0c2a006c4448ea91461006e00a801d0c2a001402f885d0036015c3758a308037067c00d9454806b217400a809b0776320439585c900ca186c3758da122de4cbc0cf8035000a017c073833d08ca02cc5a88b4515d61ebc1ce8ffb13161a9c42c40b3800a017c2328c25000a017c232833d10ba00542e4806501360eec640872b0c361bac6d0916f265e00d45778b49046217644b08bc919d61bc4247409b806a026a032c1df002900d62be8015802a001402f8a3100ca00d43b48cd880cb04a400a8035000a017c5188efb0b3e3ce430a883d10ba2d8c27b86a70d8617e47fd89a10d02055c6508c14806b001402f8015146238140cf801b000a017c00a885d006a2be458d800308b225e4a908619019100d60028e05065a067a00ac0b3002a02e43ae80b710ba0efc6618c4906e2086401a8c6b01dd005605c80651c0a116c00a80da80cb013c05c80bb00ca418205dcda120c102e605d80b7000a017c05c8b21168a2b5452e839922fa2bac0758e05033e01fc93740eb969e07d45a88e711b8902e608d80bb016e001402f885d006a02e46618b57071a3ce419e80eb223244d205dc0b7017604a601a811a81b7067c06d801b0e0d03be002805f033e375400d8b1b081224ec50e88e118da30cc3b180ee8177186c42e80b30a2a039c05d811b1ee63de41e3822d251a178c3e194db0ec6001402f8f87171e1a043f49509259102ee42e80b30c3602ec073d2f11cd613bc0d08c068177186c42e8f790d163dcc11685e301ce04a421b9281054602ea094c00524e64762073c005016e19ac4db802e816700141e080b7230a02cc4628511006a039a093c6330c9618ba091d42d03424cd208dc00501cf39bc01740db833e006c002805f28d621da05dc85d118a31ca05bc131016e0d5201bc857006d02de702841d033d02ce42e8e050c2a3a7204dc005194d0206001895c80af21741e28c3c806307947b74017824e0732005c2cb0515001605b8005013600c49b2803100ae1844002809b0016381400b80b710ba02cc590811b01021cac1c08e69005e333487a4081802e001400580b701024a7401880b316420e5c5a787f90ff6527c702809b023605f40cf80570c2201fc72d885d131625744bc8ffb25460c2414e83410d023304078838901762edc50c888d0c8e39f4905922f01ca11f42ed84df0d1611d41fa806e81771b6c36c824b091646cc0ca82be8167005c002800b016e020494e803100ae026c702819f00fe396c3fb82310e622c8ca5b898b072e25741c48dc9047d02060188057000a026c0058e05033e01fc00b80b71cb602046338b230dea2b8a040c031016e07ea018c00b117e00c202bc005001638140cf801b016e02047728ede8063380c005c005001600c40cf80b9005e02dc0e84031800a026c00580b727f9002e30a8017013602dc002800b017202cc9f3842d117632444378f0d02b63af423a8ec9058e036c7ce80570815002e04d80b7033e006ca2a80b7013600149c687dd033e07d400b885d017600bc005803112ea523c0ae827d0e560a8c8a48647251a0e448bc8335115e223415580c108da285c50c8ecf122627dc2108e1d0b09002e005800510ba036c87a8bef0d1a205c21482910cce0fda06dc85d0696351464940178136001400b8a0b005e02ee0028db8802f005c05b80e7000a184442e8a571c6644fc6c1401781ce02ec0cf8611016e217406d8a570792005a06dc09b000a07d450580da81cf4a14040802f016e001404d8e5b10ba16cc00d819f0166039c58083350c925374a158ad681cf006c0cf88b91922001470281f501660204017809b016e039c5908aff0d0614b2073c0811e0200ba04dc09b01ce048c12f81eb0a2d048e0738d9b01ce048c00d81288247039c04d8081005e02dc0028b31165e2b94599931113ae320c0918129a0a2067a091cd1f1665039e073809b016e185409181eb22fa067c00d801715f1048e78d80e70136020401780b7000a0f2c059819f0036043e7728e5281cf21749ab809b10ba186423f808122d6039c0cf8dd5003628f45728af90e162c6a073ce051779026e42e809b00421afc26e80e70a6632d43ae900a81cf026c26e86bf10ba184479e85e3172e367a04dc85d26c2026ca3787528137039c1a58611000a02fc04191f501ae026c3ae8129021e2fbc6d0845b0fa605aa087cb6b086e19f413383e304d9039e07380b50ea5039e42e9360816f001405b80e700fe067c70281f50172036e729802e816f02dc1a381230e9602dc42e81ad005e320409180db03ba043c1e580b70016385490341dd860e02da0d6c005024638140cf81ad111a286c4e0874b10321a0c7298f4705d21fa40ee88bf1c9e180c8008e1f0b420c9441f87e50aa611720eec10f024607743a580db016e21741e58c8083bb048c05b8e530fd2481a0d6c1231c0a19340cf415d90ba187c82f897482af02e418a4123862a02dc08780db1afe07ca087c0b7136602cc0cf80b7083a0be206dc0b70d2e02dc4cb800501b613a40808347183207b442b808f02ae3ccc84e85391d4e39f45f3920e81cf0d1c05b40db817602de06d801b033e) (ReplayFast.packedGroup 6 0x7f484a460182aa01c40ad84590b520b5e0ad84590d061a1434386810d9e217c1f2863125e213f430080f1189e090627e84af10be1aac7b883d10e9e089c120817d072e3edc16b8f690b6e0032318cf090c5f217c42c86c507ca019c84e8f3309d208fc25d847f22d2545c037462588fa116c011462388b2187e0ad861b917a1866450889f08fe310230ac0cd134e254c2e986d72129184601c80da8bdb0f4c06f45eb9b6e056a2d3c92907bd092e36781ed0a9203ac64286cf03da03ac0aa85490f3a056c2be85a7075a116412585a88baf11642e4c1550b534464064424b891e229c125818b0a9a144c2ef91b509d23f1c2bfc61310be18047ee84fd0afd153627c943f005d144e82b8e55292e13a2125c15b091e229c2f285e10a26092c2a64513a0ae15a47c784e9297e144c0c08e928b4f123c45383492555167e06d859d8c3a32da2cdcefd019106f60e081bd0ee515f60f28c608adf0774074454d9bba0eb22a4c15502561e7c04842f782aa1e8409542a985ee0aa22a3c6530b6620322a2c6f70dfa1d8453042cb81d20d5430282ca8a8716cc8c18ec6872f0e6c1cb817c8a831d340f840378d7600da29fc15b0072533229dc23d035d02be42780ae834f1d3c0d3441d89fa107229cc6c912ad039e30780e6831f01a40c740658cbe0192000c7a100010fa642b83e887a3217c1e8453380d24e92296c6230cf9145e31186908a2b188c33c415f8c46057a288c6230ced143e311854c89f7188c2a441618c460582017c643005d13e631e802e89d318fc01740ed81da00ba0a8c151005d130e31a802e898319a401744bd8cda00ba25dc671005d128631c802e829b0534017449f8c6e00ba0a9c153005d05660ac802e891f19ac01744898a7600ba23fc66f005d11f6347802e88eb1514017445b8d1a00ba228c547005d10fe29f802e886f1b1442f802109fa433a217c81900bd10a639884f8834f0edc0d3441d8d92189220dc5551b0110564f687448827015c1d640e78152039a1d1c76709750e661cc888086cf0d9c80341f180720e8a0c7c18f03e10986130809088171e945bf4405aa3603aa1fac75b2a2102b671180ac83a716cc0e943f380da175a0bacc171d7500a6014817487e31d342d443ef8ec220ea111c75504450fb61db9426805b00b435a43e98d76540a1f0c06d21810f6630e841487a31b1497741178686045a1e7c60f1ae50f3635d8788866336c419843cb900e38021e4c76119ed0f1e3a3882c878b1b0496043c18d8613ea1ded39701dd0af61de82bc84e309c409543498ce644da0b1c34902c501e63e48078877f1b1c9c243bb90be1c4a1c8cd9101d50e2635d952c870353ac074437faa320eb21b8d2f301dd0d5675980e8865b15040aa4325a852024218acd0101d50c2694a80ee860f3d8404842f996de03a217ac641005d0b66322802e85970d9457c42c786ca138c30e8f3d0fbd0afe0648efd02a907ee09580c902fa1cd40fd42b5908620fc18f811a85471b0c373429190ce21a439785eb1d65046608c886907422b52002c00521b10a0e002840484fb001421f426f800a0dfa090c005024109b60028b6684cf0014424424f800a28a2125c00504dd08ae002822a847f0014a1d40df800a037a006c005001908de0028f9880eb001403a422f800a43da116c0052301087600290cc83f700145d141f5800a35020f9c005269507b6002920283d700146aa41e5800a37fa0efc00524250776002903a83ab00149d041d1800a4f320e6c00527e506d60029418835b00141e641a1800a4e0a0cfc0052689065600283d082fb0014578415d800a29520adc005164d055e00288c682ab00145ac4131800a0f3a095c00516b904a600288c08237001446140ef800a2d82075c005166903a60028b0481b7001456d40c9800a2d4a048c0051695017e0028b6480af2c4475c8b0e806b001423d881916c22cd432d803500562d4c02b8b1728b6377422c8409127616243ff869b0d0e285c5088a1d0932379c4b388e11292037c6aa8489234a0f5a02bc47b01d2001402f841300ad017e34088171a923354458829f01da0d2c22983fe806b001423d8ca10d021a0c01780350fd21fc4095945a806b001423d8b61166a3284341802f0d0e1a14340865b14aa00d450b8a11143a269c4a98de712ce238402b8b1728b61164204805f019204ec322863f012214fc80d81d500de059406d84b105c6037c1eb40db923616940a380a50b9d03260028b1701be0f62048c005162e11645b0847b19321914626863f0a7e4bc480d806f01b202448ed8067004602dc239868880bf00145b08b1708121164341847b160a2d9c14140578192036c388805f00ae406c2288c4d06960fe206dc6cb0cbe3e5c150834903de054c1fe8db1046d015e388805f20361144626834b00ad03261a1822f0b4e406c02f86450a7e532c218805680bf054c02f80ec80af32649078c4d00ae008a01ac0050d0600bc3408b61166a196c52a8d4f1276224458283ad08360d0c11785a707c2406c5a58d650c4e0b5c01a802317ae05644418056817737a41748498815f18ac318819b015d02e63978ef28037006c98940b7800a4b1ca998b268167320c26d409b800a2d845ac8b4b2426368a039c34b02a901963c980730f21017e36487151d41015e0da81b10c8a128405f4035902e)) (q (ReplayFast.packedGroup 6 0xeb437b932709ae4ac42884257995202420ecc071001e02443ce838901d21d2435d815d02b6076414a885f0e42089c12b811f21f203ba0ecc79d001e024403881d9052b1fa40e841d98e921aec42186f70a02549442a8f5a83531d2435d8809047a0c7439188430a021bda038c0710495052624f80ed114e1afca7292aa80e31e740078091035207b42c88155019201c421688a7097611fc037821707e60a5481180a5814a214c64e40a5993a215c05283f880e3003c0488071029206a40f6815501d603242c88eeb01d2001407786b102ba44646458f4708d610ec24c84b113321eb47468421019a285c50c89530d6e24844f3835d0b4a07646b84591800a150e5c783ac88cf119c21d800d133252120d4c0050352074215ad2a7114211fc95541a98b220eb40be815501921ac4002814901d601c411885c908a611b423581a918ca3bf46b185b30b6e16d434289d713ba12c424d800d19a2278c4b28993121635c414081d90bd203a413386af177603da0d4c00f012216441d680c902fa1cd409585eb0e5601c42e4846b08da114c0a480eb02aa05743ce81a901d2150c077865b056a03342108fec8a873c0430d42b58f5a322c24c41a988f60eb40aa80c90d6205240758071001e02440ae879d069e109c1a181a90c020d141b9821b0bd238bc84580311d7e03bc15a87ab0b5e01bc0b281530be2150a300c3b91eaa2e420d4c3ad0686109c0a4800f012231641b783ff035232c22f5c17d071a0e7413380db084e0d0c658836f035306a49934149801e02440a483ad068e16460028b8e8293003c0488347029114461a587430d760fd42cf86508293144407782f70292003c0488155000a16443ce85eb06ca138c3ac8e490486183c3a9804f013e215c3608a030bdb199c41045eb81921e743ad84dd0696167c07685a3915a4464340845309d20fe426092b08b3f1b04755459b850217a2005c2e10015164678080c889bb1afc26e86f68a23052400780910f3a144421689ab114e22f4247855d8d060d1c756454b819204ac0aa931102f91446007854b0a2203222a5c54b0292003c048879d0aba229c21e8c4109ca17942cf815502063f7481784e88abb3c040aa454b875a003c0488e230da1152635d87491e2d14461a3809082930554007809102920d1c06444af8976152a20bcdb707590ffe7aa8524874b1ab42fe434d84da153c1cb433381da0ffa038c00f00e20ccc048815503ca44647ad80c8849700140e8c1e5115d05260f2911880e3037c0388333001e02443ce833501d2451421383b9107232c408a806b0292229c0ba81d10a49052619a80e9001e0244038914504360ee4213833306de3bac2ae8cb101de4c9c17b40718f3a003c04880df066a03a403881491c4603bc17b824b098212f4037821b13de0a548bf872901050526038800f0122037c19a80e90f3a3f3c07782f702920e9434084e909f21d640a9834d21fe1b0407643a582aa003c19980911eb6166a0a4c00f04960242038c33501d2037c038800f0122109c0a4824b86663d6c0f6c0051ca5052619a80e902aa003c1a0833f066602447ad80c91dfa1a043438685223213a4235814882f71a0c22b4071843a03ac007809101be0cd40748eeb02fa109c199879d02f603bc0388f5b0256191c19a80e9109e055406493111dfa275c3418c350e2e11fc25d85cf08a61a54037417b801e0cd40748341067e0ccc0488155111614447ad80c91dfa1a1c342911908a611ac7178149801a3d54257834501d905166d9812a814b03b435f8858801f1e7436781ed0a92003c1d68145014a003c12581550f521e9c0f285a306760d3c0ad815d115e37a465588b1074a15bc3fd81bd0d060bbc48d8591081a033420b814902f625e22d1c1550d9e07b400781e502b60eb42d180e88b4f1a0478445a38f3a4464734801d019115be45787fb09fd152e23f806e8a4b42b4907803089ff37a465584b082eb0224018817483a3057c23f40a58d9e07b40aa85490f3a02940648f0109fe02942e44145917a3c82052c6cf001e092c0aa854903a204f42d986ab224219242d986830f521e9c355815d0b9e24844da912d02d20e1448f85b3124226d4315912d0ee202947bd814483a31b3c0f6800f075a15243ce801d03a213fe30d81e4803b217c7e7834307ca216425d847f0d8a01bc07683e1003a3ccc3128f0883a31b3c2a4824b03da05543d487a70f3a03a40e8897b0c3610360ad80e902ba22bc65583a50ff606f4177856f28410e966f48609115d074609e87a90f4e05743ce89a712a6150406d861f01960e945128def23760bbc36b85970ba104f62df813b8a82087202dc52501b5003e367824b02aa15240f687a90f4e1aac0ae879d0bda270c34086830d0e1a1430080e90bd6188c09d8953027a0744258828712421aac2db85b5001e016c1c28999123e35c40a385a713d1003e2da85b70d56103484a83d703fa25b400789e7133235c20e8c9530b220c5c30a909503fa169209ec9530d561fec49086b70b6e18ca09dc0e902aa05744b589e502760f5c31a840d0b4504ee42f80e907a605540ae8287051212c42d28591062e0594066840d03a204ec09e84e905b2003423f84af00de152c9c8858b09fe4b645d9856f228d17ae34180050c3617aa31ac3df0ef604ec29582d88c670574258800d062e) (ReplayFast.packedGroup 6 0x6ae133805d0c4609b40d588bd038b18e402941ab8c46099c1ca805d04da00e4021834915fe04849b78f01091d059e18a81671c22188c133839505f1066e13380390c4506466d98120830f11fc0cf4167862a099c1ca805d0c46040c136847b071a0c9c0c3860503222c1c32d8891143627044328a430e56059c57a819b094606e435285a10c72210a0cdc26704da0174311866708e218da0b3c89114223d1c50d89c112ce119419e8b8f1d960f5c3f482e3108612642d089230d4a059c0e24191864e22f451390a70c31061e18a860504ce09b4193805d0c460e34432872b0a8218e408e8053011a127400f40b1915a370c34e405d8c46099c136838d0162017419380d28083217c07d80410bf904e61938cf5117a06aa069c04d0ece491c168827e80bb034c09580e901620c943ce826704da0e34097813900ba04841058ec9045e0604798810b809a1e7408580eb0c3a123c2ce85df00de131c19082d11efa09fc13a89c90eaa089c5fb8ce90191042e0ae85b70b6a00e4064817908c633244f18d5b0db62ae40fe810b1e51060619a89a111fe23f482789f31392279c4118db3171e1b6c408877915720b6c068c1fd0b05017613682670162034c097812b071a2e4c02e8165097603420b2c68319be00e406440d187b2072c02680d10c2e149c31e92d10be613a209cc2670162034c0958039085d04be01c81d481a702c4133839501a600e48a440d3a9c2034c0908267072a02c41928ee71b660ddc34180390c2e2bfc6748df313ae0c54664848f225e35ea069c267072a02c4192826d17260f6418a8d510cd103460a9850b0322034c228802e8163099c058839501a204e43de90bd04da54048a882f5071a1d24026935309ea4d7401183c7232a04ba09cc0d104ce02c41ca950105ea09b485d8223227d0346058950104ce034418a8139058e187a09cc0d1062a02c4a80826704da0f648a840d1915e099c3b080b1072a099c2328af50b7e540417a826d071a0344a70801f0072072c2948afe81a3013419387df044604740e5842b0e39007e30b804d0a4e15cc09c8023003e062c38e40b185ea1b3c133826d071a03a419a839301b6060419387cf0fbe1f443de80ef03961944090816501b605743ce8249030e199c1d6840f249e4f5c78788b1142e066c1428289050e22bc6558953093212c43ba89031256248410385a5016203420c3c1cb064e1e7425184ab085620bc45883ad0d023c3c2768281115e008c5fd8004830303a41c980db066a0bd4133826d071a04ac2c580ef025206040e481cb0046454418d81210416394c7a38db306ba1a040c383310ada13e2227c667094906062c5812901de04ac074833505ea099c136838d1e8e060418d802306ba0cc4253844f08ca0eb421592b122a215b4090820b1b66394c340866a889f3b9c45881550d021a0c8a8814d09d10d763ce84530cce3b9c45888af19560eb40aa86830fea0e3c258840f249e4f5c7879151123e250450b82af02ca254c834835c830312b42558db105a6114c33388b1089e1a04341818109d1162e17a826d01d20e4c06d8c9503961104074839301b6099c136838d009a1d8438e80230ae703f429341e9a05622b40f483ac8a4f185c68644ed839239ec07e82d3266206da23cc04d0ec2261217ac5a90f3a099c136838d0caa04ac07483350726036c3b084ed0ae61f1464a81210416072c23c889704df0134046803909e6185c064811d12b2149c7d883011dea16842c5882705ea09bc4f9447983961104046808b094e11e495385ef831a17ba2b9c761009a0f24094866d0fc615cc2bb8ffe8cdb45440e5866d1162270c22983ad0856129a336c6810d06185c23a8959031a13e2335c453066213e217cc03905f11956a80826d0caa099c1ec83150c0a16a4a70839516e219a601c8afe8cab16a4a7083952a02099c1368c9522a22c1c090800115fe1d2402683c907de346403741ab888206aa2d4c7df0fa21ef409082670eb609b4193808d0b525404322811c8b530e34074839301b6072c32886450b511946229846509464ac41d6464b88ea1e42322c6bb0f29190e0a984e88c8310fc27c4571888217da09bc0fd039242cc09b847d036d13b630e84ec8a53540430b8267009a09b41e4876107de01bc2948571178618fe6f98314803f389c00f463d8c2e04e477a802f089638fc2904639844a1d9c19382fb023a201c11146378ece0c9c04685ad180a04722d8c153005d163e3078bb1261a13dc730804f0a4215c42c785b08c6b336c6d946338e6a1ccc0be4623aa0203a41c980da8c3f0d1c30a461b8cce0fe230ac60f03b614343a987611daa1afca37933d0bf9180607684e88bd71a042744591a05604aa24fc3ad0256111e815815483b3229c22385e480e318ac7ec869e801f16440078071093e03a404881d90bd517c635d8743138a1bda2f5c74709cd164600780711eb60242288c4550439127e0ec8071001e024424f83ad06673d6c1a58747086d0bc61a5802318a20bc4199449f97f20766007809100e21aec3ce874903b20bdc07786f7093e055c376449f801e01c43ce81d905ee03bc0958155093e3b9a280c4d70bee04be0e5812e893f02442a486bb0e921bdc2cf825788a61d2435d84d70bee110423283ad069619420ecc00f012201c40ec879d04ae114c3a486bb08ca))) (q (q (ReplayFast.packedGroup 6 0x1ac15b417f86920a7478385991832481c36285db1da5038600a848f078e01ac3078bb102fe1782035c61d0b3a178495580e100d50f1e2478e6302ae1efc45382d525550e9e046851686d730040cf42d5887e00bc04fc09f02b21fc20c5c5df09aa137c0c58fdd05a90c360a98c9485db04ac152c1e505490b56955834b0726457c45342b78bc2062e7ee82b7031610d474882d4856f1fac285806905a905fe7ee817e854b3b9c0aa423f98f613ea0b1c4591629005600a834922d102b642f83e481530e9c2f04015802a02a439680e3015a0dcc7d0823f02c631842474015802a058c4198e23091e055c1868e6e82c7005445387bf06d500560b180a90e5a39cc00a8fa1054a123c630823f88a6489c79c4163854a058c247823f1cdd0a960b1900c82ff00bc82b84e882c705fc24785dd078e058c73741ad903616620b1c2ed0bba123c072834900de183c1a1816308720a940d680830ece13bc1e785ad0a1e008c26282b710a617e21e3c0ff0c1e13dc2c7881b0eaa0b7a035c8a3078e229a00ac01500d6055a0bfc0e507b23ce40bf8cf5114d0f661ec8fce874f153428985de847f388c3398ebd02c60d0c8bf8215047d0dae0ab8832861b1efc186883311363af41a1819d035a10e411f406b8f9e388ca5f80ad074e229c035806d06d63e7a1ecc8a3078f33d40ab41618912020a05fc161017d0f1622183da872f0e5c18c815a872b022c2ac43938fc201bc75e85e10316229a1c0c60f09c61d4c3b0812103b611a41e28ed50fbe1afc869816b28de01bc2fe85af06c21a041349234859b057424d82cd131a13ac3874377916e0eb20c4c1890d060dda0c4c76d031222b21bbc12b08fe36cc34084f90ada067c19ed02b075905fe630848f067a05fc620842d088222c4457868109f213a42b4843f1f8e177c2f2857f267105fe0bf88b086bb13540424359891e229c3f587cb02a616c42ca84510cce3b4a0bfcc610d02123c27483590fd605fc80643599cc21c5a19ec48f02ae315c169c89f11460b4c27c84e917a64cc218dc47509f10bee35d874709ee433a12cc0db0c460964074403190be1aec3a384f70e4a42fc17d87e9001e00c418d80ef206e2e3c45688af042e0eb4341845303ca17dc216815307f50c6e42f86bb0e8e13dc392845501b642fc17d8d8f142e254c0fb90371776086407442df90be46a42fc42c1801e055406480051dfa1ac49bb8c2b10ea1ddca08868705be12dc160431580fe02440aa91a71b1d0bd697892b701050b4642b86cb0d922bb2142c36d10ae43ec97841c98ca630ea097c0651721027e0a9805d1f2e03b202ec4510d921e42000c26704da027c193800100ba188c1c680410ece18e4112812f023a31f442191e704723ddc31b85af003e4a1c0b280051ca62e3c1d683fb07ee03b442a8c872a2905963cb89a5075a4074228879300ce214c8bd8d24803f1d9c1e482c700de072c00f412f839215ca090c3590c3d027e00081650c46099c0978001013e082c007812102ca03bc095862304ce187c18a8db301d20cd40ae8039019209be35891530cb61a1c3428a17115e42642e389d908d6163465c419184de007a04fc00102ca188c133812f03220594000805d0c46099c13680390d7a1d8467c83c9025601341c680c90fde2e3c1d688af08a604a434186170336072c1f7806f013e082621f93ac8337129c21582f4832300040cd812a82cb09b402e82851882229c000826d04ce188c0b2848f0d0604ac01c8043222d0596168826d050a310400082670c460174026812b071a059425d806f064200e430b82f501920be43f783f30412064434083a510aa228424a8e6d0a8506461338285097601bc136838d0c46013419082d100720be4000812b0c2e04dc13384bb00de017413683f3041231040008191046e0c6c1928c7b00450cc61928c7b04fd0c9642b86c901da0ff218dc4bb00de0234237827f10ae2fc2168c26d050a3104133862300ba0e341e4806f039617bc453428585a209b4142806b04ce188c02e838d06920bd424e88a685f3479ca7142f58c2e0134728852685a30004095847f0d06066e0cd828799be0322142c2670c4600e4142847f00d60a1c168800105b740741d642d184da10b47a942878002032423f8f0102410a16136805d000222a421683ad02563ebc815812084ff0a64a0f866709423fda13ac4750ccd088e2dc912909990836106823b0a3d08868dc86c30cbe1e4423a8451087e199c01192b100e5081e3fa8220839f3d34330909283571b0c405864a81af035c3c8400184ce188c01c80008083088c045863680030e5457f804129c218fc1ca8041000206ac8a44001872a0104a708aff039e04840008b07035618fa0e7c3950082538457f863f072a2bfc02094e104ce2dc4301835880830e5457f804108020174311826704da0e3419381cf0e561cbc192804d0c720f2408e871d1086072c2d7806e839f073c708831482cf1e440f780d7887e01ba020c39502ce01040cd81cf217901061038167072a1cac133805d0c462e3c4568af50d021a0c309804109ba167c1a5806701da035c05f404190c61cac1ca8623064a0e046ce804115fd081e0b38267072a188c0d588650c06081c01c914906b21852103c167039f099c13683270c461d9c11283d90a8235dc63e811d03c6022403380d7039d) (ReplayFast.packedGroup 6 0x18c04b80b5019e28c43ad85cb0b3e085c35e86f709ae4c9c0a8c3f502a245ec121418587ba06a437440cf802a2c248ff8b0a816b1d641294063830a079403188b0812f001c00e87bf0526007400387bf013e4aac28580cf012e32b414f8325270d025e95583fb053209044534063830a018c074833500020794048801501d6056c0ae801d000e206434086850d0e025c05a80c90d52033c1d6828308060a5c4b5897b07ae12146db82e3055a0b742af40cf8f7e027c955824305b20a642288ec4816b001c015801c80c706140f28007003a018c05a838d072e02dc06788b1012f1a0404b40cf82c61efc8b494bf097601bc19183c5042a4e741b6811301aa215c8f384511eea09da05ac18503ca22c40c2801501d6033c10e8603000e007405a83ad0122018c06486a901be07940ad815d0f7e1a0434d86850d0e025c735829722d252fc4bd84bb091636dc03783010fd24e7402e83a501aa214c1e2880f06e5033e0c281e511620614003801d016a0eb4048806301921aa406f834f03ca0054075815b02ba1efc3b686810d0a1a1c04b94bf0c8e12ec03782ab052e25ac4bd89bf0382033c3ff8db6819f1aa424c84b11206246c4a082ef099e41fc2db85c7028e3fd41ef895d055e332461a86df0ace033c71042979bce24842e38ff4852711fc16a4243812e13a4120c4bb00dd061600e8007002a06140158605080907060e08407090d06161f28063030a07fe58f8d9d164106de342868705d90616031801523fe101205ac7bf013e10cc7e790ad097611fca554063800e00743df88010d8606ac8c7805d0f2610fc9789169297e12ec26184a1016a059c14b82c3052611cc1b9802301aa51bc0c281b6803b018c2be801c817b19642b0401d80c6056c00e800703a2328400286810179018e031801503fe181494141ff80c639bc0a4801c83cf1814598406380c6181400e801500c6087422a94a080c7018c00a8243166105364a482a0817b1f3c3a18e3d1eb6217c3228e55017905260a683e480c70f940a4806316421fdc4ea801d029b0d0c2198b6910d1018e0a48063003a41241a693208293001c00e87cf21f21d0c35d8e3d029a3d6c42f864503ce395405e868108fa189429b8f871c2a47f40a486e4817b43e40f386bb0f9e13e416c84bb08fe02f41fa85f0829b001c3e787430712139c7ad4063802a2dcc58d401d829a15f40a6824b002a05340758007027a05340038015003a016e07481e5116207940ad86810a8203ac02d8f09121e03c45ca8304803b0534031822f02aa001c007815b003a0eb465081e5002a03ac0ad815d000e1a040ff895d03a215bc3f485a5254605f43a783bb25e218c20ffc00713c6150434386850d02079400a80eb015a02440ad80071e1203c431785db25e20b64120852b23d9018e0a680e1029a02441178155002a03ac0ff80e902b607940008335134223fc4bc89a3129e018c7e0840c83ff05340aa8091002a03ac003801d05ae0eb20a6c015029a07fc58d8b1f1aa22c820ffc14d002a47fc0ff42ed80f606f44a682a084870cb482441ff9dca319a0a6c015029a2c6c302886902af0c6401c80b6829b001c0a68397016e1d3c0f8414d802a001c824839b1ba2219c567872b03e10076056801d086633d40a99158812f11fc3204007829a22b40a688af000e1a0c0ad809702ae116412183ac829b05340ab8097000e0054075815b03fe001c07041ff81d204ac3f780c90d0622ac12183ad034207fc308414d812e001c0ad81571cd2058a003c157012e0534438872b000e534a169c05f10cd090e28e84bb08fe4aac7a941d998fe394a0a6c14d002a0fcc58d414da3fe05320b1d201097611fc8b48f52829b00541c88d14812f0bb40a680972672055c07f82b513a9053604b801500be21946058c42812f05341218163029a025c0ec814d02ae50bc1698b1282c707640a6815702c62c54169cc6111621a04169847f097601bc64a85490b7a28c21f9cb25272a2c7a0ecc015029a179c30281d887b300e456941d9802a05341ec81d910c90f662f3860504e221a20a6c157029a4a9c1ec88a1255615d472643d982ae05349538c951a0e12ea0a6c157002a0f641ed814c87b3217c00a8ec9029a10cc1a183d90af201bc94080ad10b201ac36280d4829b05341f2803904390f96136886887b710cc45042b5a54e0ad425d8c9487b310cc1ec43c7a43e2bf21b2c0c90fde0742167d03d01910a9627b91c6854713dc15142a18916381c2434243a11a27520ecc739163e423c6db8b0e829b093c0f9909b0549035e42f8c76816b2e4c06b4073854201ca035d2251eaa456200ac0b5002a1f1469e86bd1c92055a00ac015016a0d1c0ad800500d6105a0a5c95d0fd225a435c4015802a02d40a58af700d62c242848bf8829702d400a814d0f9e0b3c2718365048607640a58a311ba22b2a167c0b5029a1f3c00a8e4906ca090c42b87530692142453082ce829b053400a80b502ae34f44d5861f26720f1c5fc88ad1ca61a0450082d2878f2c0c57f911f15e905361a380b580d639bc05a806b236902d62478bb109aa183c2f0806b01520d2400a826d1cc213a49be80b50e4e0534365829724d21fa45c78412853b11441ae417f916222b422987e90e1903860f288b080d7038434183492556183c00a8c61115a114c3f4817f0dc2)) (q (ReplayFast.packedGroup 6 0xcf400880c90d6203ac19a80db0cf604ac6e680a480630044075820b000e1d2435d83bf006222bc37d86f90fb6095a054c27f008f004409580910086082c0aa80a901d608bc00780e902ba000402380c900be511c0bc81810b6e16d42318db310961a1c006404780220cd40758091025600e43aa80db019619ec6e6821d09ee3c2407885db05b214ac9828ab9008e279446d8110815300440488043045e0554105800f01d204ac00380a90192017c0c0860f069231040f6848f0726040c45380690786042a054c0390022010c0aa81e7091e183c2f0818b0151079e0088f310255010e021801103b206ae09581a103ce1a0c16182868087004407481d902fa0244101824f025600040d08335008603ac0d580c904621aa49de8ce8835700440ec81a1008603ac00080e902fa0244101885f03561a0c2d9864904b2185c27b8211174203f42ff421189ee1b0c12782a5044e0bcc3cd852b1c7e112c3158521136a011c49c825080870044048817d01d204ac00380430c1e09dc06487ef085107660ec801102560324670829301fd076601c818781261a0c15141038c1e004409585e1031603fe81e83ac81271b0c049875509ee217c23e8fca802303fc1a6801080cf001c1dc8cb10fb2061a008c06700220074302809680230764033801101fe040c00383c9095e0844a3486810c2e13a427c8ef51c7e0cbc1f784788423001c000806706d507660008067056e040c00881e7000203fc0ec8a310951079e3e28007050612bc23f821083b31af400383c90ec20ad2033c01101fe040c24790ec808b123c00382171e823104272843f0089004603380111a5d019e0338011000221a479881e680cf0044033810300020b0c434860503b10b0e35e87c50e8e42ac72685cb1016138426b8a6109f61e62033c067072203fa033c1030d7a1f1400380ff07921d84026859f0dee140426b8066802300442ae810280230cc408187c50d7a394c3f4879314c2004213fc2170c3d00462718010833f001c21e889d05560d0c24883f91eaa054c1f38c95095e067a11fc4af20ce086c1818a9881ff03fc10e82c31f4a21a2108c6bd04fe11d429941ab850612ec0d540ff82061d9408180ff091e2f0a07fc23f042203fa11fc3470205084608186bd0f8a2f0c27187530692084424786750a8a367c11f42c38206001c161843d00a90ad625785711e81085e35e87c510e5029618680a5042e12ba052c007085a0ad43b0830d112e12bc2cf83211d2e091c052849129fd0c36003842d09d20c3445343318a12040a161c1030a120b0a10fc21d10d107ce2408e5281ab3e8406a821f0d9201b43cc851508a106a6003843d01ca123c3f54103800e06a401e810303e50bb6302801c820706a4003803d0662040c5878465035228c461280391689040e0d48007007a040c0f9c1a9000207cc433803900bd0ade8248b328207001c0d4803d06b20cc40d482ed211e040c0038e53074a097c1ec82b6874b001c5a3842d091e229c30e85df09aa0d2c0a44391807203fa1acc1a9000e00f417681a9072200041ac4391869a06a21acc293000e0d641b5d04904bd0d6672987e906b106ae5c980070d86067c0d5847f04fe01ba1accc6108a61a0c66a8007085a05fc37087cd0d990d3601e80068663001c0d48b79007a0002196c6250559048e361885f10b24bc4273845109fa021428c8122864b1b0c42f80e710b106a60d4832516922bbc0e38d96864b06a47d2824f064a0c1c436432583523e945bc431b8b6619244d843139dce1fb4229859b17d10c1640d8f2e85db093c81442d7800e10b476682d685c7087443242dd800e10b41a18163050612ec23f806f05322fc4856849125d10b5e003834317222fc47aa8592835306a410e82d712022b6216bc1a9043a428a161c21d00390ade6f98b4481270efc42f8eef0126176c8ed845105b10a8e45687e905450ab618d84e902b2008a151c75505450aae003843d068631641ff8d208543114414bc41d09890a4e1418007085a12ec23f8b9300de0a64190883106610a0e003842d114e1fac2d8845108ea1e1c1a586671cd909de42f86c31ffa216427e8122838f182c56c41a98352071c24782770c1e02a213bc1c7091e06a4129860f03821784a308fdd0bd5094e003834904873b6c120c85501cd071e0d481c7042b1a0ca3441c7835226dc0e0c7550d860d9a0d4c007085a06a41db81331a3a00240b783431a423af41b5852502ea020c7d381c702be4ce464384f8835306a410a848f03810856003842d0c1e0d241c980691f3a0d2c07f8c191cc2176c3c141c18c1e062c2f041a9800e10b40d4848f06b2190c3f541a9800e3f4c216860f056e225c341817e829336cc773868108a613e44fe8c0081af3ccc2f040cf844e0c4a05ac5db28de0f845e8409795ca473459940638e5e2c8200ad2b508660d0c1ed8cf5280e060c292400780c615f40038063002a033a00ec00110d1001e031857d012e005400380d71612310c0a44007800e007404b83d30169035e7348062812f018c00a80d7203a025a0a8c39b1885035e2be80cf80021a0c4348ca11885025e031857d00c63c7c04b801d00c6005406b9283188e3544a6240978d06018e00e80630d7a001c3df8097016a033c07483ad17f21d6c2cf85cb0dee4c9c10b84d702a1033e003801d0f7e) (ReplayFast.packedGroup 6 0x3ac013821d066a11ec077865b0122206409e80c90d5200b40be8767064e18e4023804d044a0f0c08e8c7d10860be411c8f7703ee4a1c0b2800f09b6005450b85c112a60d6a016c6a9051a080c1314027800e019c064847b01de196c074809102ba2064016817d0ece0c9c01380db0c72011c02682250786047463e8843248e0be411c8f7703ee4a1c2d08e0d19e606e41d686a5134a02cc4de4027800e03bc19a805101221aa432d815d0196009c7f685b70b6a107c018810f12ba26f44b98a430b8e0e0c235800d0ace30e48dd4031800e03bc32d83351fda107c207805101221aa40ae9493288e01d402982ef0eda07f48dd8233127e05cc4aa402d8d52196c14682030e62524c0168051208e0cac18b8937137a275c474894b133a2e645218255004a12c40dd8048805b213c19c833b006200b46d74067800e1c04077865b01d202440ae881900ce05f419a80510082036c065802b001e08bc26d80752132285c3a085b70b6a254c4ef91bb09910106023804080eb001c077865b0122003c0aa822f062a102c84c85b70b89019e003874d01de196c048802b09b6285c4a981f101ea036a02cc00120922be4596886900b23ae45974059800e08743018b37147a00e401584f710be2b9459889cb0e7a0262023c3270786034a018c339109e01647468665019a00c402340538b6e165c01682ef0baa26a4a364051884219940668fec8063108433280310b9d011e6788620806326b44d38c45142e0d7c36b8892803b054c75b809e8023001c077815d0021005647f89c9129e01f436f401183ca1cec0ad4007803a005401880070d0606a4247900c800f007400a8007006232140088133046d00c600e80150eca007400a8007087a00c4052848f002204ac4538155008e0d0c0a44031806205543418145000e321400a40458e6216640644031802a001c6428010802b001c00e843d002a014c7a0823f008a1a0c11b804501d6007400a800700a6014434185b3087a3d0432386bd0f8a0d0c4d88a99134626ec49a81f70426086c018821d07724b3408a856b0aea0a5a018c03102fa001c2e685cf0d3e131c0608e4d00ea3484064838d077208c406d810d04a1014e022815500a60eb403380a50b21019e0298215002a001c845801c80a701140aa8015003a02a40958f3100ce067a00ac045003a005402983ad203a001c028812b059e058c01880070d86048c42f84830772216444b92f109ce0a8402e85190a3604dc5d04053802a007401880070686014c0b1828305ba225c25784bb0772451410780d51a41014e00e8343008a001c00a843d01d600c432485b30636268c02980c10b9e08742418fbd228a2e4c28a931b01a9014e0038683068634841dc8ca505ad0056022822f02aa003c048801d002a04ac19e8031049e001c21e834300a607dc8a2836d06e63d546518491088a01ac1ed40538db64b941894015808a03ac018817d02ba007405280150c9216cc34180df075a0ddc49088fd0ff61fe44da81d3027e0a6c315862d0a5e050c0a0800d040208a40f04045800e00740218011002a02940188045203a2b82022c39f10d1010e01e821c802b001c22688bd00290076081801d0062010c02987c5008a1a0c08881a080a7010c00e810302aa014c095820b1b6607a4341848e80870074003804302150446003842d02fd042e00e80e9006205f4048810302aa014c095824f223627246d98bf713c21a0473082c08207040c00e8031000e042c02881aa8217007401881a1003a03a40818155015204ac19a803102fa000408880c9021635a2088c10300620cca085c0eb0b6a16dc018817d02aa02a40958dc7001e03242a585c90c6608c40bc89d713ba11b4006849b19a224f40fc88e9177635d2054c007117a1f3c0544103803a001c081804380a2010a081c01d01d603a4018800102060554117800f02fa0244101833502ba04ac127820b1b8e390c88d90471e8e22b42db85b513a627cc342800d188a0c2c8dd80cd0b09040e00e809102aa029407580e9006205f49ba80c90406150412c401d800e00446428007002222f408887cf015202940858031003a08741658455020504460088007190a0044088813b0039044600080312a15042e00388bd0062304c91e92cf1881040e5fc938f1ca502a67908006803300644da4053990a001a018c007006222f405483b100a502a600388bd087a331c62a4053800e00c46428007006222f402981390389014e01881030216014c3eb8007064e1d9c45e8bf3188202a425788a2821f0cd40658c3519a236d41ad91bb05761b542cb935105dd014e00383270ece22f45f98c4100a6124c454933b05fa4792054c0310216087408180a9021e040c2d98e5b0492000408883c703022b4ca76867a83031cbc0138ad48223000443540a9806202a4085c007064e1d9c45e8bf304e5040e018874f000e0c9c45e84f717e631040818e15108e468471641039a4641c478440a981d203ac11780db066a19ea013c0cb066a249c42894dd187e245462286590cba17445dd82050b8a009c0798110814b001c45e86190fae33d42578d2a806300c41298011000e00c41db81d9025612fc1558047888e0eb2018c0470022010c1058155001e03a40958007066a02a40188761014a0f0c0c48617079201bc0e5832f031a0642052c0110256)))) (q (q (q (ReplayFast.packedGroup 6 0xeb40ae8031142e28646f389f71e8e16143f480ce80631b0c42f8f1100620a7c1e08451201d01160a080358256070431a8154806322347888647065900be077812b27b6000c7748a1712ba244c077837b0f5e3d1488680a48017035c074809101de0054018872b001603240178035075a031c0be8203008a1b1c3628c1909ee014c8ed909d035e191c19a814f080233f2063c0d7002a0244018800b01921cac193805a815f1824785849880b7016c04f403581ae03a404880ef002a493c50b8953151a05f480e809e805f00ac007400b8e5603a407785bf0e021aa4398817d01aa00bc0078155000a02bc72983d3006a285c50c891313ce50445f08c8b1dfa44644c186870dbe0814005403581de05746108d651e9a0c5c6458efd22321a1c23584b0805f036c35480e901de05743b68035015e0f4c0178f111ca60ea450b87fd0ffe1c144ae8953066a43f41c3849b096203cc111894103fa23d41ab82b1051d02be07480ef075a0166001895d171e1c147fa403581de05743698035075a00bc0578a1712a645dc02c40af81de05747a680598d06322c17480ae806b1edc3dc80c7021a322c7a2856319ca12c2018c0d70122005401880c9006a003c0aa822f01ae03a404880ef002a016450b8a111226379ca0a923b1efa05f40fe833521fa23fc25a809f0d06394c2dd82e90ff2003202cc0d7012203bc00a80591b0d00d606b8015012200c401580c8800f001c01a4181800e0ef204dc007013505fe003827c82f3001c1154173800e4cba0b4c00726d50596003837082c7001ca684149800e51520a2c0072035050e00393ba8283001c0ea413f800e073209cc007288104de0039436826b001c1844133800e45b2094c00716b5049e00381288237001c08d40ef800e03ba091c007165104760038adc822b001c59b4111800e2d7a087c00716a903d6003867e81a3001c5a640c3800e2bca025c007163100c600380e901de057438086a90062003c0aa8005204a2e3c0258a171432244c4ec89e719ba1b6c5f0941100c20344456404b9ca640946b28d871e9a191c18b8efd0d021a1434384f9096214ac4578be105ca292c4f24031800e1aa440c80e901de16fc3b6807b005e1a0c02583a91e22394c4de8a170ffa1ffc458891300621b6c36c81fd021e030c07a410f800e03bc7888a1112de05742ab84cb23de049c2dd8199001903d60ae87088097001c354881901de05743db804b142e286c4ec89c110ea018405780c39e8e12644d780070d0603bc326845d20021a840df860c815f0434377404b800e03bc3db87b90c9a0f4c40c815d1e9a22440868385123e0cac34186a9015e26f44eb887500c222c40258193096102be4c386a9199202bc80889a109a21b742dc40af9302334466480af06a60d44259884c805f00bc00e866708b603d203dc0070d5203a4077815d075a0cdc001840f13ae21d40308f45093601ec2588905128e030c087888f03ea3d9c50b8a11055e24844b3925f02d25302087c40f066e1ee40868f4d0cc228447f68cfd12ce05a482240c3800e03bc07483ad081e0574063810d111e07d47b38a17018608144898414821b1ee432740c7881e0cdc33080c71fd9035e06b8047168a04345bd8b48821b001c06b8b4d021a4e7c0038b1f169a17d4623402f820600749588ff707f20a641a5806f08a212f4017410d81ae011c00a88670e564a5c06a810b860e21a206ac60f064e035206bc04705a6001c02380d71d722d5457f8b210832527c3ab410389821f0416a40f9803a0fe490786670c4a03d623a82d881af005402388670e564a5c193860f052203561e182251aee013408e82390269034e31282d8819f306406782a4808f011c00a80d30d86219c395836681a72de431a8b46819b2e542328cd7116102a650b8a1d12a62384009c45f002502663ce807f0d8620043a680758f263c4c42082eb0651011e03a80470152026443440a9813e0052052c4651fea32ac0eb85c2813f1d3c2cc8e6109ee3064047853b0c49002e0fe800a80eb01d45a4854104c101d603a807d849e219a03ac86910ce1cf42a0860b158d016e3078074808f011c013801500b6219c434872b00fa00e40e386030a7e00ac1b38039077e398460c806700ea106442b808f0d02176c50e8301063a377475380f880fb219c3958869008e005403e80998072071a03ec603064e01d6003802b06ce398460c808f1e6617842f18e150a2e15d42d6852d22da210a033c02b0b32183c60c84db1e66191c2f0405b800e011c5af874f10d207c41de40598c8e014e2cc8c190c1e035a023c015008e2d2472987e910d2481c1834047804e0054433824f0e7a394c3f490df240e2b1a013cafd16f2009a020cb8f0ef20ac42114027960600540138ed915ed009e0138041005b0d54434402795fa406456f4015800e005401381d50002001c013809101de005409587af01d6196c4468a1b1382285c4a989a701d20574016824f066a3d1c6e380510072036c10e80cb1776290c1028566805b001c013809101de005409587af01d6196c4468a1913ee285c4d3891301d2057401883351e8e371c028802d062e105433184cf0b6e03142e94031883e08148a6402d8962081c2c09126804f00041768b2d002a2de4599401580020054003805902b600d4125805900b50056003805901d2) (ReplayFast.packedGroup 6 0x7c02380eb00e2036c10e801f01de03a432d801101960cd47f6841f00a204ac06487ef02ba01ec0cb88ad115e285c343868508d6269c4ec80190876354c82982b3131e12e42e3870e80f70c5c03040718786007c0238011025603243f7812700060f245c783ad00e2154c03788af0396114c0cd4071803e03bc0ae80e9002204ac00180c9008e03ac19a87ef171e0eb41e4876100a20f0c32d8127115a22bc0308453062e066c3da841f039609bc67e806f07de05540fb8f3480c33d1c6e38c8b0961011e1c08002803f000400f804710d20d1c288405981e2169a026cf65032e3a3418b40318c1e048200fc01f005f099c017803119de2baa018c2670022386a017c2670022386c5a8401f803e000443480d70022180c302812104bd007e00088690022000406b86030c0a0484a40837e80230004008401992a60d6c43480e88023000c00881f3005e03a40ae80ef00221c0400186cf003203ac32d801f02b602a46a7401f805e006400180110e861aec00f8a3100620eb200fc0ef01d6196c00187430d76007c007802d064e03a407780030e860eb40fa8cf3019607dc63e80da806300c401f4049827621a2016c85f155218940164045868e000a01fc85f0f2a10dc33382f1011211f4016403187ba298482e402f80220064001851110d100b63ca86670046056416c84e9031e15ac07a401f90021ef4110818520b9006600183470023000c008801f146200b4077815d01d203240be802f01d603bc32d83ad02fa032401f801902aa003c00286b11b1e22bc50b8a19134e27644f390532822322c77e82e10d0e0b3419a86b680330eb43de86bd08f603bc32d80c919160cd47a38051006216cc34188ad05d21fa43c8852b00e218ac00c855a80630074018842b2562059c21f880501a500c6018804c807f03ac30383350eb203bc32d817d019205746458f47007e055400780050b921ac46c7846b2132285c2da85b713b20b3201fcf47191608c4028847b0cb6206402c893712ba2ed4357846b09320e3c4728949121a012407b80a321b616dc0558fed0802107c02282ef0d0600fc4568703124101663b6865b0d9e206464189811122100402285b30d060372022c059006300c418f8624805b004400f9049165e43a4572401f802200b400f815b000e092a00fc0eb01de03240748003003e01140308155001e00143588d8f115e394c50b8a1913ce1de43bb8c8b1dfa0b8429586810d0e12c416c84f9066a264c0a981450d6e01bc2a9853080c30c9c077865b0eb61af43de833500b21a0c32d88ad01621fa42a389bc80b31ef435e804d08024ac467e82d503ee15d437f404d803a00c4285845b0c4a0c3c333880505fd0116077865b019203a4001875b075a06d419b840f19e6285c50c8fed03ee279c0628f45191632340aa80050d623c0488c86b708cd007e193875b0c0608741e1822518fa01340f18247011a007c2708360805b0044016803590d218146218af9022a28f4597845f023e32cc457402d805a00441b54031803a0b6422884750696186a016c011218600b40189049022900c68248b2f00b2219a016d04916150046001801101de057407480c9070205f4016802f82b608c408f402d8022000c1c08a31005a0eb2008c0110006400c27187590c1e1d4c01792771e7a44ac4ed85fc802b12f40374011802228c400a402d805a000a00ac003002a00b627187590c1e1d4c0178ed524ee3cf49b08d2d10ae13cc2f6841a802b2c448748ae08023004408d80030eb6138c3078bc308d21f7c0b590d300de0d8413491e88023004400182c700590046008810f00061d6c0188015027100c62718555223204a2017c613012a3cf483540118006004400ac50d058e1d6c3078ed5178611a43a981db0d7e1f7c895945102d617f41ca806f0cce1304351851680230cd4163860f0022103c6044011a1a22dac06086471fd9002e0f786988007035c048800b02b603a4077800302560fac0be8141002a39840e08bf48007005406b80910016046c00880031db2056a001c15b1bd2032464587310d521cac07781df01d216fc001802f1716285c489803102aa0014780911917be4a94230898309621b7c4a0820503fa0a2a018c0e902b6000c1d6817d01c21a043418103003a13a416c84bd08a23adc037834b22b60c8c22982c4805f000c1d680ef02ba003c36980350d021a0c00e84e90c8e00c2008c0d70016046c008815b1db20052001cde901de057419b80031b6e11646ee895d12f216248758379014e140a008c0d701de077c0ad80e9012200542df80c9005e0f4c008800f02aa001404d8b8b1ece40945ef92a5142e07f44ec80610b063bf2008c0ef03be03a440c815b01de322c6f480111c822e2c7b38a17143a08144ec88e100c212644a4831103ca28da008c81902b603bc0ae87b90f6e00d434086830206007427482d90c8e12f42288d4f00de0d2c50b8a1d22b62764470845300c200440db40358f6e1ee43ce8de91916161c45680bb037a12c43f482ef006a073c50e85a111c2211201acc211aca3d3418b4031866a33f2017c3ad202601ea005c0d7002a002c0a0802f006a093a017c0d701de0244005812b0f5e0504074815d002a01140be82031ece107c210802f02aa082c88d8cc913e63d1c2c2402f81de04ac3d7817d04063d9c210841f005e)) (q (ReplayFast.packedGroup 6 0x401d802f057a0c64824408f800200bc01d82bd0632219a046cae50e7a2cb2017c02f0a8200ec031c3192a15015600080e30c3a4c4c2f184bd09821354037917f041e03b41f0402f800200ec0d18055005e00e45b98063163d00be09d8605005d015670880010076068c58d8b2d07363ae401c8b2e8093007c019c001084e0d0c07c402f965e1cbc596401f803e00cc18c801f006600bc05b404384e21ce4965403d8c520002017c039003e00cc79c802f07361122019c033003e00ec7d24033800200cc1228001006600bc01e8049008609ea024c0010eaa183c024836710364a7c76d4033805e007c1c68069010a000410c876100aa093449886bd262a138499c80330ada15e4729854c810b0e840b9402f810a00bc0ab801e80ef31c400040578002027c193874f010e0e8c02b89311db601dc28381a710aa13c409684d5106a1c9429182a904b6044c699837480af00042d784df10861fa472984c100ad0216000801f010a0232045c8070b56210a042c00100d200bc04083270e9e217c27b805b0086022c42b92f119c61e54a0d87e91cba321c78481a51a520fb426980851ca61222045c001003e024c27b809501020e3404f83270e9e217c051808b014a06c48ed81a5011e34a491b83ed24424c7c12d946681170004193808b07964a4421293151dee096c1f840a39e121a0401584f70e9e01fc05180a508fa32bc45680c10fd2422485a40a59c2a375a051c02b00fe022c40385ad08b60eec4218caf0266030405f409f800208ec616409d81860ed408e402f805e027404f8001003e02dc2a78318813f007c0a8839b03fd0276000801f016e068c18c409b8346000200dc01b000102561d0811c81270e845674069897e0002017c001003e00bc046402780024b340348026805f000401783ab007a0462025c7591dd900be000802f003e012c046c03d1f49012e00080430c060004193876700923b6c2d783e32172210a024c241000100be082801f805e007c025802f009204445bc80d08097012c2408b8e80cf00042cc8541013e019a024c049005e012c00f8cdb1385020600087430d760932038c00110be20043618f79092e0f441dd84510e9e0bcc5f2405180021d1c7ad807509cd00be038802f00a2020482485e6810301c4028802f003e01ee5fa8e6080e301c400f84f710d2219c301821d0e5603ea03ac039012501c60008325003d0146028802f003e00041a3885f0c1e039c18285e10bc615d44338edb049d019e0ca83cc805f00bc02440618d761d3442f84f70c8a506c30b80fd18ae17ea024c049003d00be00f802f236a3982017c001005e007c029c001007a0d1c42f85990056183c0d6805300ce039c353807f0bc615d450b84c7279e244c0fb86df04c1013600080e30c3a434200fc04d00c2043c09b816900020184026801f027e32f40a189d480cb00043de86bd00ba3702030c04d00c20194433873700e2412457240718002007c2a7821e80db1d6403a406596222c8454a875e80c3007c43380478e56011a019c001043200ca02bc57b02c21792028c02f0001013600088670e56007c017804780023b545018752804300040108213068a4bc4a038f5509d100d60009151008a13849068034808b000403780f500f2419c27485050a32508a01dc03d000100d603686bd22a210fc9304027800224c4037821b050a0002008c0030021007e01380351e72007c58f8b0f08122c7c8fb8c46803f007c75c9049165d00d6000801f005f010c434401f804e007ca854027821e3ae4068401f803e015c43380010c52042c3978ad50d2628ca00fc057003e407400c401f96423ae458f40198002090c009c4c1226d0046326817a80070d3c000c001003e03a40ee8011003e04ac000815b01d2057407780190e0207940018335013a0ae436789531bce004c4bc8c831716353c7b28f89195643f43d981770ee5007e000826d003e00640008027217e418c627401f8032007c000826d0076035a00fc00104da035c00c8011164a007c1a38b1b0e7e2b8c01c909f1599007e00094d280330044000801906ca04aa00cc00104da00d4017800104da035c008803080030004008801f009a06840be80ef008a03ac32d8047000604ac074815d066a371c028848108aa036c10e80cb00c2100420f806505ee363c4568a170d0e1a144d3801920a607e432b406590be42fc17d8ba108e23b32030c0cb0cb622447f68a17109e269c6a9404d808e000c00f804d0072004442f87490d7642fc1df9237047a061c4098f831ca6022ca0b8f092a2a427416c404d802201340744045808a011a026c85f0e9203bc3f4820b07764c245368227075a02047fa40478022007c02381a1025603243f7812701d203bc02680db00c203ac32d80cb066a04c47f688af0802114c25384a513e20d8a030c04d0022007c02381a1025603243f78127000603a40988335115e114c00f80e901de00443a984e301823f745d886471fda10041fd848d09490136008801f008e068409580c90c6605f43f78003024e03a40ae80ef1b8e22bc229846d00ca03ac11887ef1916018424d804d131a285c4ec86b280cb004400f812b019218cc309801f01d20cd4008812b02ba03bc3a984e321da030404a86471fda1004210841f024a154424689cd07f61e7417b80650dfa0b248de40478492) (ReplayFast.packedGroup 6 0x279ca9583f68007006c00c847b01220324004817d0e6200540aa8e9f13b2006c014801f0122285c6b289e501921aa40aa800f000a136c0bc86610005002600c8093012a01b408b800901e2028c2608103026604fc0ba801700c1006600d80c9012220641d680df003203ac012817d0e6200ea012c01b01d601a406d821d0076006c00f865b08ca02447a28c8b115e1ffc382843b0932267c0178a171436269c6f389c11fea0e2c08381090baa133c012402f8036007c0488d65005d00ee00f801b005202443549493288e11947a28c8b1162126421d898f005e285c4ec89210b8e12e4675402f8036007c01480912206104417740198036037c1d680c9003205f401780e501b500be00d801f00520244a2384650bb222bc4ae87fd1992320c5588d65220a3d143b940298036057200fc0ef0037007c00d802f0e5600ec01480430222059439f86bb0186031404780b1008e15dc02480d28087010c014801b023a048c1d9818110d1010e014803b0036007c021822d017e027443440438052006c0178135009a08740bf40298052027c01d4029805200bc021808d00363e948244043805200bc127801b0076010c0ca80fd0b31010e014802f049e014c01d40298086011c00f808f007603cc058857701a6006c0148049818e135c024816300d5012600f808f007603cc058857701a6025408f802f0e56083408240438052006c024821d00b621a4021802e80b7012403b806d00bd012603b80290092016c01d801b003e02540808c191cc2176c0d983a71d4d016e043803a809300bc01d872b003e0254049811700da0024078809701ee020c09384f106ba4c7c29a8269089d00a600f8029007603cc04787d101a61aec017872b175602c426b83bf01b100a6014801b00b608749904029803e016c12f80930036087402486530b66007c04a83d310d20c6c34189a3142226ec34f80bd147e3b1c014888c809301b402d804900bf007c049801b012a02ac0518f5502a1016e01d804d005e1cac00d805b02020c8c02f407780fa00ea026c04d0077006c03b821d264200ec03b80b50036087a025c6bf009501de01d8047808e00ba01dc01b0076087408c403b807600bc00d93210172098202fc60f005e1cac00f8095054e017c063806f03063cf490780bb09aa11dc0d8807680bf183c26f85af0bc60f3c041403b805e017c94b803b003e025403680c101d2045c00d80f10252020c004809301ba05d44f8815f00c302a438c8060805f219c01780b5003602da05ac01f003602fc7d2409f803e022e04a8f5a81131af421f87c70412245c16c8ac501d90186260848909f100763de86bd236e04e400e8061065a189416c856b018d021602093610d7e1802016c093012a1d3c036802d013e1b1405580ed02a100be017801b03022192017c01b005e0b8a03ec01f00f7217c090402f810a022c03e802f003e022403e808b00f600ba044c85f012a024c036811701e2002407b80a30106136427e84c504d6097429a856b0cce204c09984a30112005a043c01f0036217c05680411832004c36280c7000101f6043807c8117007c04a91df005d021e00d82e300a600ba026c01f0126006c04a874f01e20c9c043808b0cce01341fc400b83de04bc32f86670252029c00540858036511200ac09502060074063920f01ea0cb414c801480e7024c086847100e500be017801b1f4a542a03fc46f053e0452017c02f00360b8a017c02f00360214433402f805e01f600d938a805f00bc00d801f012a045c078800903ee00ec72d88672702219436d8603176e04cc50c8a2a805f01f43d78b45103201fc3ce801f1cea309422f8b1f1ca600ba04bc0e9025101f603e801b29be219a03ec07f10ce006c01d80b6809b27c4054403b803e00e60708095012601b408b80f10252050c09f84d90a7a4e8a017c095012601b408b80f101d204a40a184c1027e082479382ad09b23e2a00dc01b003e02547ad801b007200ec017831900f9010604a88588037006c020803b005e0c648248096803704c400d4041809a006e00d802f00be38440a44001816a0002001c003008101ae035800082a31494000414584ca0002097c12f0001050e1688000815b02b4000413f85ea000209dd313000100de01b8000802f005c0004139997a000209bc16d000104ce31d800082630af4000412d8d160002094c593000104960018456824331dc000411f9f26000208bc16f000104562f48000822732c4000410f87560002004c0090001043608b800080f301e4000410b8a720002082c369000103f61e6800081f7139c00040d981b20002041c083000103e6978800081ef141c00040f5a15a0002043c087000103ce1c4800081e33b6c00040e99a3a0002073c3e9000103968b7800081c7000c21140e1833a000206ecbd10001035e1f3800081ab523c00040d3a2fe0002068d3150001033e498800081974b3400040c788620002062d157000103067d38000817f3bac00040bb9c5e0002058ce45000102ae62c800081530df400040a781ca0002052c0e30001028e1b78000812b0d0c0004093884e0002047c219000101b61db800080c70ee4000401b800200ec00f83430036018a030c00102360d0c35e801d236e01b413c86250f1a0b62017c001011e00bc15e803b009a024c58d8ae50e6e117c0308b2e8127))) (q (q (ReplayFast.packedGroup 5 0x3c2438f8f3301a10026001874d00c601a401b861709ee0b7a002c003068e006c001800502b639a403340058012024c00280030003217c0908041015a306436280008013006c00483ad203a006c00280db02fa0e741d6846501be000c038801f10be183c080812d1ff6191c0594009803e006c1d6800501b6000c004815b016e0e649378071001d0026001806d00ad001600d800502b639a402a801f00360024002839702b60eb408d800301322f64508885f0c260332004c09b000b0014052800300c6039c2cc40058006035403180568007006c001815b0012005a001c01b000a07b400180050012006c00f80290f7a1af423d80eb0ca61d64993804b00f2155407c80cb098e08740089038801300247298004802b031c05d81531eaa035c037400b8126008a004c01b0012000a002c01b00060014005801d0495002e00d800502b60eb4005801f003600140ad83ad08b2102400186bd0f7a04e40be80df03d6052c4574005803600540648019012600cc0aa800f000a1ac4011c01b003e02540758d8f115e286422989e725c5006600d801501920eb400c8155001e0014010c01b0052007c35880eb0cb6363c4578a1913ce1de4645828907aa0b9c2d290988033006c1d68b8f0036000c3de86bd002a043c0be80c90fd21ff43ff80650f261e4402e8855050210fc00d8029003e033c1d6846501be03ac23d80c90cb6006406d821d0bb225744b18de7190625a44e08125220a0f7c69a8681071e00d448f80210142051a00cc063004d005600d801f0006032400a803302aa003c00286b1003222bc4468453143204544f391428033191c04a8efd0b461a040a980850fbe214c72440158036000c1d68465115e002680180048007006c001815b1cd2006c004800302b6005400bc007002d005600d8015002f00146334009803600a400f800302b60eb400584590812032404886a9000e00240be8731235e35e400b80db220e37740e183af12f625e4506891319064a64313401780360eb400d801f02fa04ec0f586471211002e00d85d68013006c048803d0036007c01480db02b60eb422c80df016e3e449378a3312f615943dc86611bce0c5c11a84fe8007007c014801b000611ec04880c9103219343418009002e0f4c04a8093001603ac18d8a111376363c6b28ec70f72038c0b886a1288e3d1c22e400b8d0622b43f480190c1e002a00cc6831d6e1f0c0538cd50251002e01c809300fe002c42986c90286042c0398fa1004604dc3cb4011934e004200bc01b05b6000a004c01b057d000e00d801f0032000c075865b012600cc00d801f012a03240aa800f000a136c88c8a1908a6) (ReplayFast.packedGroup 4 0x1ec003400980360b6c03a8007800a006c1b28005003603243f78e53003603240038009000a000c00f801b0fde0bdc0aa86b10042002c1d64009800a006c0018141000e03243f78009001a01fc312832d011201140c1801504ea0b62006c01b0a85002600d800302820324031800900fe044c31280888013006c07f8004800f000c00d801f0282138c06480310026183c5d8875302fa051479e864704621e748a88e8703f50016001801b0255000e00d8003000a001c35d82952169001e001800501021d0c07d8f5a800b007c00d8009000a03ac00386530b66000c0158155045e07243418e5306820cfc89287fb0ff214bc7a3800c8013006c007802b0005001e00f801b00060014004815b000e03ac32d84db1436270409e801101b6070c35285a11be21a143408d35143a23840aa874d09ee005c0278a1f0a46112c69b84f8802f006c0ad8819049207940e880b7015e1fec0a640118a82000a004c01f0036002406d80030e9a0014075865b09ee00ac0aa800f045e136c50b8de7002205f421b839d002e0eb4049803f00461b1c3f480ed029e1c8a00bc003138601647474011803e006c00280eb0cb6000c01584db1e8e0554004821d1436270452180af13be13dc42f874d0e022064124806d005a1d041d6831513862e3c0fb86810fd2)) (q (ReplayFast.packedGroup 2 0x8c003801b000a0eb404980d500010016002902b001b002400d81548017002400f800300360bda004c00700f6006c1d6901d000e0144003807b0036002c1d68005003e001c00d80eb01221ebc004817d0d86217c27b8d8f142e379c4e18d0b13960e7430b80da8017006c16d8007053a03e48ef40098012) (ReplayFast.packedGroup 1 0x380010116006c0048003093d000600d80090006082c0e880090016006c001800d000a0eb4049820b045e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473313 : (runProg 6 (evenMask 217) (s2473313,get4 s2473313 0) p2473313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h105 h107 h112 h122 h125 h127 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473313 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3837,Z858,Z858⟩,Z1481,(R u107 (R Z2222 u105 105) 107)⟩,⟨⟨(R u71 Z303 71),(R Z3100 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3968,Z1004,Z1004⟩,Z1599,Z2382⟩,⟨⟨(R Z521 u91 91),Z3390,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,Z4058,Z1163,Z1163⟩,(R u100 Z1826 100),Z2594⟩,⟨⟨(R u70 Z667 70),Z3620,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1343 27),(R u7 Z1968 7),Z2730⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2880 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3897,Z895,Z895⟩,Z1500,(R u100 Z2269 100)⟩,⟨⟨Z368,(R (R Z3206 u122 122) u125 125),Z368,Z368⟩,⟨Z1048,Z3988,Z1048,Z1048⟩,Z1633,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z563,Z3452,Z563,Z563⟩,⟨Z1200,Z4096,Z1200,Z1200⟩,(R u100 Z1847 100),Z2642⟩,⟨⟨(R u7 Z706 7),Z3701,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1385 27),Z2011,Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u91 91),Z3921,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1523,(R Z2326 u125 125)⟩,⟨⟨Z421,(R (R Z3311 u112 112) u127 127),Z421,Z421⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),(R u121 Z2523 121)⟩,⟨⟨Z596,Z3519,Z596,Z596⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4137,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1889,(R Z2672 u36 36)⟩,⟨⟨(R u48 Z755 48),Z3762,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1417,Z2121,Z2782⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3052,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z983,Z3944,Z983,Z983⟩,(R u63 Z1543 63),(R u48 Z2345 48)⟩,⟨⟨Z460,Z3339,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1731 100),(R Z2567 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3577,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1297,Z4165,Z1297,Z1297⟩,(R u6 Z1923 6),(R u100 Z2689 100)⟩,⟨⟨Z814,Z3801,Z814,Z814⟩,Z1455,(R (R Z2166 u105 105) u122 122),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3854,Z872,Z872⟩,Z1485,Z2239⟩,⟨⟨(R u71 Z311 71),(R Z3104 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3972,Z1022,Z1022⟩,(R Z1611 u64 64),(R u63 Z2396 63)⟩,⟨⟨Z533,Z3424,Z533,Z533⟩,⟨Z1174,Z4077,Z1174,Z1174⟩,(R u100 Z1830 100),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3641,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1978 7),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2884 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),Z3903,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1509,Z2283⟩,⟨⟨(R u1 Z377 1),(R Z3210 u122 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),Z3994,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨Z567,Z3483,Z567,Z567⟩,⟨Z1210,Z4100,Z1210,Z1210⟩,(R u100 Z1851 100),Z2646⟩,⟨⟨(R u71 Z721 71),Z3712,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1389,(R u100 Z2038 100),Z2760⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2911,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z951,Z3927,Z951,Z951⟩,Z1529,(R u48 Z2330 48)⟩,⟨⟨Z434,Z3317,Z434,Z434⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,(R u121 Z2531 121)⟩,⟨⟨(R Z606 u5 5),Z3545,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u121 Z1260 121),Z4149,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z771,Z3775,Z771,Z771⟩,Z1421,Z2132,Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z989,Z3948,Z989,Z989⟩,(R u63 Z1550 63),Z2360⟩,⟨⟨Z469,Z3353,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4041,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2573⟩,⟨⟨(R u6 Z638 6),Z3591,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1309,(R u70 Z1938 70),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z828 65),Z3809,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1460,(R u107 Z2201 107),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2854 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3873,Z878,Z878⟩,Z1490,(R u107 Z2252 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3976,Z1032,Z1032⟩,Z1620,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z551,Z3433,Z551,Z551⟩,⟨Z1186,Z4084,Z1186,Z1186⟩,(R u100 Z1834 100),Z2623⟩,⟨⟨Z682,Z3661,Z682,Z682⟩,(R u27 Z1377 27),(R u71 Z1994 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2890,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z907 27),Z3907,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1513,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z386 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z4002,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),(R u57 Z2499 57)⟩,⟨⟨Z575,Z3498,Z575,Z575⟩,⟨Z1215,Z4118,Z1215,Z1215⟩,(R Z1874 u5 5),Z2651⟩,⟨⟨(R u71 Z729 71),Z3733,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1393,(R Z2061 u112 112),Z2766⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z975,Z3931,Z975,Z975⟩,Z1533,Z2334⟩,⟨⟨Z443,Z3321,Z443,Z443⟩,⟨(R u70 Z1102 70),Z4023,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1715 u36 36),Z2548⟩,⟨⟨Z613,Z3564,Z613,Z613⟩,⟨Z1274,Z4154,Z1274,Z1274⟩,(R Z1904 u69 69),(R u100 Z2681 100)⟩,⟨⟨(R Z790 u112 112),Z3782,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1426 u91 91),(R Z2141 u58 58),Z2791⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3084,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z3954,Z993,Z993⟩,Z1563,Z2365⟩,⟨⟨Z474,Z3376,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1775 100),Z2580⟩,⟨⟨(R u6 Z647 6),Z3598,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1319 u122 122),(R u70 Z1946 70),Z2703⟩,⟨⟨(R u65 Z835 65),Z3826,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1468,(R u107 Z2213 107),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3877,Z886,Z886⟩,Z1494,(R u107 Z2259 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3199,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3982,Z1039,Z1039⟩,Z1627,(R u48 Z2440 48)⟩,⟨⟨Z556,Z3441,Z556,Z556⟩,⟨Z1193,Z4088,Z1193,Z1193⟩,(R u100 Z1839 100),Z2633⟩,⟨⟨(R u7 Z700 7),Z3670,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1381 27),(R u71 Z2002 71),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3913,Z925,Z925⟩,Z1518,Z2311⟩,⟨⟨(R u65 Z405 65),Z3301,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1655 1),Z2511⟩,⟨⟨Z579,Z3510,Z579,Z579⟩,⟨(R u57 Z1225 57),Z4133,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2658⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,Z1413,(R u57 Z2081 57),Z2771⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3935,Z979,Z979⟩,(R u63 Z1538 63),(R u48 Z2340 48)⟩,⟨⟨Z453,Z3331,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,(R Z2562 u58 58)⟩,⟨⟨Z622,Z3570,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4159,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1914 6),(R u100 Z2685 100)⟩,⟨⟨(R u1 Z798 1),Z3787,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1451 u61 61),Z2156,Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3095,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3962,Z1000,Z1000⟩,(R (R Z1586 u91 91) u127 127),(R Z2377 u112 112)⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u107 Z1783 107),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3615,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1328 27),(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨Z847,Z3830,Z847,Z847⟩,(R Z1477 u125 125),(R u107 (R Z2217 u105 105) 107),(R u63 Z2820 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2835,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3839,Z860,Z860⟩,Z1482,Z2223⟩,⟨⟨(R u71 Z308 71),(R Z3101 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1009,Z3969,Z1009,Z1009⟩,Z1608,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z527,Z3412,Z527,Z527⟩,⟨Z1168,Z4059,Z1168,Z1168⟩,(R u100 Z1827 100),Z2595⟩,⟨⟨(R u70 Z668 70),Z3632,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1973 7),Z2732⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2881 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3898,Z896,Z896⟩,Z1502,Z2276⟩,⟨⟨(R u1 Z370 1),(R (R Z3207 u122 122) u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3989,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z564,Z3469,Z564,Z564⟩,⟨Z1202,Z4097,Z1202,Z1202⟩,(R u100 Z1848 100),Z2643⟩,⟨⟨(R u71 Z714 71),Z3707,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1386,(R u48 Z2019 48),Z2757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u91 91),Z3922,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1525,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z424,(R (R Z3313 u112 112) u127 127),Z424,Z424⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),(R u121 Z2525 121)⟩,⟨⟨Z599,Z3521,Z599,Z599⟩,⟨(R u121 Z1249 121),Z4138,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1890,Z2674⟩,⟨⟨(R u48 Z758 48),Z3763,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1418,Z2122,Z2783⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3072,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z985,Z3945,Z985,Z985⟩,(R u63 Z1544 63),Z2346⟩,⟨⟨Z463,Z3341,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4035,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1733 100),Z2568⟩,⟨⟨(R Z631 u69 69),Z3578,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1303,(R u6 Z1924 6),(R u100 Z2690 100)⟩,⟨⟨(R u65 Z821 65),Z3803,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,(R (R Z2167 u105 105) u122 122),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2844,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3861,Z873,Z873⟩,Z1486,(R u48 Z2242 48)⟩,⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3973,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1612 u64 64),(R u63 Z2398 63)⟩,⟨⟨Z537,Z3425,Z537,Z537⟩,⟨Z1176,Z4079,Z1176,Z1176⟩,(R u100 Z1831 100),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3644,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z1988 71),Z2739⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3904,Z902,Z902⟩,Z1510,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z379 1),(R u63 Z3231 63),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,Z1638,(R u57 Z2493 57)⟩,⟨⟨Z568,Z3488,Z568,Z568⟩,⟨Z1212,Z4114,Z1212,Z1212⟩,Z1852,Z2647⟩,⟨⟨(R u71 Z723 71),Z3713,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1390,Z2040,Z2761⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z2926 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,Z3928,Z952,Z952⟩,Z1530,(R u48 Z2331 48)⟩,⟨⟨Z437,Z3318,Z437,Z437⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,(R u121 Z2532 121)⟩,⟨⟨Z609,Z3546,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4150,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z777,Z3776,Z777,Z777⟩,(R Z1422 u91 91),Z2135,Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z3951,Z990,Z990⟩,(R u63 (R u27 Z1552 27) 63),Z2361⟩,⟨⟨Z471,Z3372,Z471,Z471⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1768 u36 36) u43 43),Z2574⟩,⟨⟨(R u6 Z641 6),Z3593,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1312,(R u70 Z1940 70),Z2695⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,(R u107 Z2202 107),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2856 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3874,Z880,Z880⟩,Z1491,(R u107 Z2253 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3979,Z1034,Z1034⟩,Z1622,(R u48 Z2436 48)⟩,⟨⟨Z553,Z3434,Z553,Z553⟩,⟨Z1187,Z4085,Z1187,Z1187⟩,(R u100 Z1836 100),Z2625⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1378 27),(R u71 Z1997 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2892,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z3908,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1514,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z396 65),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4003,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨Z576,Z3501,Z576,Z576⟩,⟨Z1216,Z4119,Z1216,Z1216⟩,(R Z1875 u5 5),Z2652⟩,⟨⟨(R u71 Z730 71),Z3735,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1394,(R u57 Z2070 57),Z2767⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2936 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z3932,Z976,Z976⟩,Z1534,Z2335⟩,⟨⟨Z448,Z3323,Z448,Z448⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1720 100),Z2554⟩,⟨⟨Z616,Z3566,Z616,Z616⟩,⟨Z1275,Z4155,Z1275,Z1275⟩,Z1905,Z2682⟩,⟨⟨(R Z791 u112 112),Z3783,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1428,(R Z2142 u58 58),Z2792⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3085,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z3957,Z994,Z994⟩,(R (R Z1582 u91 91) u127 127),Z2372⟩,⟨⟨(R u27 Z477 27),Z3378,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 (R u100 Z1777 100) 107),Z2583⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1320 u122 122),(R u70 Z1947 70),Z2707⟩,⟨⟨(R u65 Z837 65),Z3827,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1471,(R u107 Z2214 107),(R u63 Z2814 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3878,Z889,Z889⟩,Z1496,(R u100 Z2263 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3200,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z3983,Z1041,Z1041⟩,Z1628,(R u48 Z2442 48)⟩,⟨⟨Z558,Z3443,Z558,Z558⟩,⟨Z1194,Z4091,Z1194,Z1194⟩,(R u100 Z1841 100),Z2639⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1382 27),(R u71 Z2003 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3914,Z928,Z928⟩,Z1519,Z2317⟩,⟨⟨(R u65 Z408 65),Z3303,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R u121 Z2516 121)⟩,⟨⟨Z580,Z3512,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4134,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2660⟩,⟨⟨(R u48 Z746 48),Z3758,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1414,(R u57 Z2083 57),Z2776⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z3027 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z3936,Z980,Z980⟩,(R u27 Z1539 27),(R u48 Z2341 48)⟩,⟨⟨Z454,Z3333,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R Z2563 u58 58)⟩,⟨⟨Z625,Z3572,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4160,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),Z2686⟩,⟨⟨(R u1 Z802 1),Z3789,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1452 u61 61),Z2158,Z2797⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3096,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3965,Z1001,Z1001⟩,Z1587,(R Z2378 u112 112)⟩,⟨⟨(R u107 Z504 107),Z3385,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1155 71),Z4054,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,(R Z2591 u122 122)⟩,⟨⟨Z656,Z3616,Z656,Z656⟩,(R u27 Z1333 27),Z1952,(R Z2726 u61 61)⟩,⟨⟨Z849,Z3832,Z849,Z849⟩,(R Z1478 u125 125),(R u107 (R Z2218 u105 105) 107),(R u63 Z2821 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2836,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3840,Z863,Z863⟩,Z1483,(R u48 Z2235 48)⟩,⟨⟨(R u71 Z309 71),(R Z3102 u122 122),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3970,Z1013,Z1013⟩,(R Z1609 u64 64),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z529,Z3415,Z529,Z529⟩,⟨Z1170,Z4060,Z1170,Z1170⟩,(R u100 Z1828 100),Z2601⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1976 7),Z2733⟩⟩,⟨⟨⟨Z35,Z2882,Z35,Z35⟩,⟨Z897,Z3901,Z897,Z897⟩,Z1505,Z2278⟩,⟨⟨(R u1 Z373 1),(R Z3208 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3990,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,(R (R u48 Z2461 48) u64 64)⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨Z1204,Z4098,Z1204,Z1204⟩,(R u100 Z1849 100),Z2644⟩,⟨⟨(R u71 Z717 71),Z3708,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1387,(R u48 Z2025 48),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2909,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u91 91),Z3925,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1526,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z431,(R (R Z3314 u112 112) u127 127),Z431,Z431⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1687 u105 105),(R u121 Z2528 121)⟩,⟨⟨(R Z601 u5 5),Z3522,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1251 121),Z4147,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1892,Z2675⟩,⟨⟨Z760,Z3764,Z760,Z760⟩,Z1419,Z2124,Z2784⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3946,Z986,Z986⟩,(R u63 (R u27 Z1547 27) 63),Z2348⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,Z2570⟩,⟨⟨Z633,Z3579,Z633,Z633⟩,Z1306,(R u6 Z1925 6),Z2691⟩,⟨⟨(R u65 Z824 65),Z3805,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,(R (R Z2168 u105 105) u122 122),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2845,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3866,Z875,Z875⟩,Z1487,(R (R Z2247 u36 36) u43 43)⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3974,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1613 u64 64),(R u107 Z2419 107)⟩,⟨⟨Z538,Z3427,Z538,Z538⟩,⟨Z1178,Z4081,Z1178,Z1178⟩,(R u100 Z1832 100),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3645,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u71 Z1991 71),Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2886,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z903 27),Z3905,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1511,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z383 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,(R u57 Z2496 57)⟩,⟨⟨Z569,Z3491,Z569,Z569⟩,⟨Z1213,Z4116,Z1213,Z1213⟩,Z1860,Z2648⟩,⟨⟨(R u71 Z726 71),Z3715,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1391,(R u100 Z2043 100),Z2762⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z2927 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z972,Z3929,Z972,Z972⟩,Z1531,(R u48 Z2332 48)⟩,⟨⟨Z440,Z3319,Z440,Z440⟩,⟨(R u70 Z1099 70),Z4019,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2537⟩,⟨⟨Z610,Z3550,Z610,Z610⟩,⟨(R Z1263 u91 91),Z4151,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1902 u69 69),(R u100 Z2679 100)⟩,⟨⟨(R Z787 u112 112),Z3778,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1423 u91 91),(R Z2138 u58 58),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z991,Z3952,Z991,Z991⟩,(R u63 (R u27 Z1553 27) 63),Z2362⟩,⟨⟨Z472,Z3373,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1773 100),Z2577⟩,⟨⟨(R u6 Z642 6),Z3594,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1317 u122 122),(R u70 Z1941 70),Z2700⟩,⟨⟨(R u65 Z832 65),Z3817,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1465,(R u107 Z2203 107),(R u63 Z2808 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2857 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3875,Z882,Z882⟩,Z1492,(R u107 (R u100 Z2257 100) 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3980,Z1035,Z1035⟩,Z1623,(R u48 Z2437 48)⟩,⟨⟨Z554,Z3437,Z554,Z554⟩,⟨Z1190,Z4086,Z1190,Z1190⟩,(R u100 Z1837 100),Z2629⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1379 27),(R u71 Z1999 71),Z2749⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2893,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z3911,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1516,Z2304⟩,⟨⟨(R u65 Z399 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4004,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1649 1),(R u57 Z2503 57)⟩,⟨⟨Z577,Z3508,Z577,Z577⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4120,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1879,Z2654⟩,⟨⟨(R u71 Z732 71),Z3737,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1395,(R u57 Z2072 57),Z2768⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2938 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z3933,Z977,Z977⟩,(R u27 Z1535 27),Z2337⟩,⟨⟨Z450,Z3327,Z450,Z450⟩,⟨Z1105,Z4026,Z1105,Z1105⟩,(R u100 Z1721 100),Z2557⟩,⟨⟨Z618,Z3568,Z618,Z618⟩,⟨Z1281,Z4156,Z1281,Z1281⟩,(R u6 Z1909 6),(R u100 Z2683 100)⟩,⟨⟨Z792,Z3784,Z792,Z792⟩,Z1439,(R Z2143 u58 58),Z2793⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3087,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z3958,Z998,Z998⟩,(R (R Z1583 u91 91) u127 127),Z2374⟩,⟨⟨(R u27 Z480 27),Z3380,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1778 100),Z2586⟩,⟨⟨(R u6 Z650 6),Z3613,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1321 u122 122),(R u70 Z1949 70),Z2713⟩,⟨⟨Z840,Z3828,Z840,Z840⟩,Z1475,(R u107 Z2215 107),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2865,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3879,Z892,Z892⟩,Z1497,(R u100 Z2264 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3204,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3984,Z1043,Z1043⟩,Z1629,(R (R u48 Z2456 48) u64 64)⟩,⟨⟨Z560,Z3445,Z560,Z560⟩,⟨Z1196,Z4093,Z1196,Z1196⟩,(R u100 Z1842 100),Z2640⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1383 27),(R u71 Z2004 71),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2903,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3917,Z931,Z931⟩,Z1520,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z411 65),Z3305,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z4008,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),(R u121 Z2519 121)⟩,⟨⟨Z586,Z3515,Z586,Z586⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4135,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1884,Z2662⟩,⟨⟨(R u48 Z749 48),Z3759,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1415,(R Z2086 u43 43),Z2780⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 (R u107 Z3028 107) 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3942,Z981,Z981⟩,(R u27 Z1540 27),(R u48 Z2342 48)⟩,⟨⟨Z457,Z3335,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R Z2565 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3574,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4162,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1918 6),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z806 1),Z3792,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1453 u61 61),Z2161,Z2800⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3097,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3966,Z1002,Z1002⟩,Z1589,(R Z2379 u112 112)⟩,⟨⟨(R u107 Z507 107),Z3386,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u107 Z1786 107),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3617,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1334 27),(R u7 Z1965 7),Z2727⟩,⟨⟨Z854,Z3833,Z854,Z854⟩,(R Z1479 u125 125),(R u107 (R Z2219 u105 105) 107),(R u63 Z2823 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2838,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z868,Z3841,Z868,Z868⟩,Z1484,(R u48 Z2236 48)⟩,⟨⟨(R u71 Z310 71),Z3103,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3971,Z1019,Z1019⟩,(R Z1610 u64 64),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z530,Z3417,Z530,Z530⟩,⟨Z1172,Z4061,Z1172,Z1172⟩,(R u100 Z1829 100),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1977 7),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3902,Z898,Z898⟩,Z1508,Z2280⟩,⟨⟨(R u1 Z376 1),(R (R Z3209 u122 122) u125 125),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z3993,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,Z2488⟩,⟨⟨Z566,Z3481,Z566,Z566⟩,⟨Z1207,Z4099,Z1207,Z1207⟩,(R u100 Z1850 100),Z2645⟩,⟨⟨(R u71 Z720 71),Z3710,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1388,(R Z2034 u36 36),Z2759⟩⟩,⟨⟨⟨Z141,Z2910,Z141,Z141⟩,⟨(R Z950 u91 91),Z3926,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1528,Z2329⟩,⟨⟨Z433,(R (R Z3315 u112 112) u127 127),Z433,Z433⟩,⟨(R u70 Z1093 70),Z4015,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,(R u121 Z2529 121)⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1252 121),Z4148,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1895,(R u100 Z2676 100)⟩,⟨⟨Z768,Z3767,Z768,Z768⟩,Z1420,Z2126,Z2785⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,Z3947,Z988,Z988⟩,(R u63 Z1549 63),Z2354⟩,⟨⟨Z468,Z3352,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,Z2571⟩,⟨⟨(R u6 Z635 6),Z3589,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1307,(R u70 Z1935 70),(R u100 Z2692 100)⟩,⟨⟨(R u65 Z826 65),Z3806,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1459,(R Z2169 u122 122),Z2805⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2853 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3868,Z876,Z876⟩,Z1488,(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z3975,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1617,(R u107 Z2421 107)⟩,⟨⟨Z550,Z3432,Z550,Z550⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,(R u100 Z1833 100),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3651,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1376 27),(R u71 Z1993 71),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2887,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3906,Z905,Z905⟩,Z1512,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z385 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4001,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3495,Z574,Z574⟩,⟨Z1214,Z4117,Z1214,Z1214⟩,Z1869,Z2649⟩,⟨⟨(R u71 Z727 71),Z3725,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1392,(R u100 Z2049 100),Z2764⟩⟩,⟨⟨⟨Z188,(R u57 Z2928 57),Z188,Z188⟩,⟨Z973,Z3930,Z973,Z973⟩,Z1532,(R u48 Z2333 48)⟩,⟨⟨Z442,Z3320,Z442,Z442⟩,⟨(R u70 Z1100 70),Z4021,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,Z2541⟩,⟨⟨Z612,Z3563,Z612,Z612⟩,⟨Z1269,Z4153,Z1269,Z1269⟩,(R Z1903 u69 69),Z2680⟩,⟨⟨(R Z789 u112 112),Z3780,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1425 u91 91),(R Z2140 u58 58),Z2790⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3083,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3953,Z992,Z992⟩,Z1562,Z2363⟩,⟨⟨Z473,Z3375,Z473,Z473⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 (R u100 Z1774 100) 107),Z2579⟩,⟨⟨(R u6 Z644 6),Z3596,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1318 u122 122),(R u70 Z1944 70),Z2701⟩,⟨⟨(R u65 Z834 65),Z3823,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1466,(R u107 Z2206 107),(R u63 Z2811 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2858 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3876,Z884,Z884⟩,Z1493,(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3198,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3981,Z1037,Z1037⟩,Z1626,(R u48 Z2439 48)⟩,⟨⟨Z555,Z3439,Z555,Z555⟩,⟨Z1191,Z4087,Z1191,Z1191⟩,(R u100 Z1838 100),Z2632⟩,⟨⟨(R u7 Z697 7),Z3668,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1380 27),(R u71 Z2000 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2894,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z3912,Z921,Z921⟩,Z1517,Z2306⟩,⟨⟨(R u65 Z402 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),(R u57 Z2505 57)⟩,⟨⟨Z578,Z3509,Z578,Z578⟩,⟨(R u57 Z1223 57),Z4121,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2656⟩,⟨⟨Z735,Z3742,Z735,Z735⟩,Z1412,(R u57 Z2074 57),Z2770⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2943 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3934,Z978,Z978⟩,Z1536,Z2339⟩,⟨⟨Z451,Z3328,Z451,Z451⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,(R u100 Z1722 100),Z2560⟩,⟨⟨Z619,Z3569,Z619,Z619⟩,⟨(R Z1291 u58 58),Z4158,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),Z2684⟩,⟨⟨(R u1 Z795 1),Z3786,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1450 u61 61),Z2154,Z2794⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3088,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,Z3961,Z999,Z999⟩,(R (R Z1585 u91 91) u127 127),(R Z2376 u112 112)⟩,⟨⟨(R Z496 u43 43),Z3382,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1152 71),Z4050,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u107 (R u100 Z1780 100) 107),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3614,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1327 27),(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨Z845,Z3829,Z845,Z845⟩,(R Z1476 u125 125),(R u107 Z2216 107),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2869,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3881,Z894,Z894⟩,Z1499,Z2265⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,Z1631,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z561,Z3446,Z561,Z561⟩,⟨Z1198,Z4095,Z1198,Z1198⟩,(R u100 Z1846 100),Z2641⟩,⟨⟨(R u7 Z704 7),Z3696,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1384 27),Z2005,Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3918,Z937,Z937⟩,Z1522,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z417 u105 105),Z3308,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),(R u121 Z2522 121)⟩,⟨⟨Z590,Z3517,Z590,Z590⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4136,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1886,Z2665⟩,⟨⟨(R u48 Z752 48),Z3760,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1416,Z2117,Z2781⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 (R u107 Z3039 107) 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z3943,Z982,Z982⟩,(R u63 (R u27 Z1541 27) 63),(R u48 Z2343 48)⟩,⟨⟨Z459,Z3337,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4032,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1730 100),(R Z2566 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3575,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),Z4163,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1921 6),Z2688⟩,⟨⟨(R u1 Z811 1),Z3793,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1454 u61 61),(R (R Z2164 u105 105) u122 122),Z2801⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3099 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3967,Z1003,Z1003⟩,Z1595,(R Z2381 u112 112)⟩,⟨⟨(R u107 Z513 107),Z3388,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z4057,Z1158,Z1158⟩,(R u107 Z1789 107),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3619,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1339 27),(R u7 Z1967 7),Z2729⟩,⟨⟨Z856,Z3835,Z856,Z856⟩,(R Z1480 u125 125),(R u107 (R Z2220 u105 105) 107),(R u63 Z2824 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473313 ok2473313)
