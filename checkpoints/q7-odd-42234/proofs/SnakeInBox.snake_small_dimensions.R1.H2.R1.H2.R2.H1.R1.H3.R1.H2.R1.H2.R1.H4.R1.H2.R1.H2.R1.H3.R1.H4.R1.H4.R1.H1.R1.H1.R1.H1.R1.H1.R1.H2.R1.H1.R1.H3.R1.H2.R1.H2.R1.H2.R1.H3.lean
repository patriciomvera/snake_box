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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16912449541) (lf 548869) (lf 548869)) (lf 15906250925) (lf 7449747535) (lf 141303419347177)) (node (node (lf 139273) (lf 126454038577176) (lf 139273) (lf 139273)) (lf 103366241058964) (lf 14832730268) (lf 3350935)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 130857454854310) (lf 3359031)) (node (lf 6641602578041397330052) (lf 9445602264933595545760) (lf 68727060930605) (lf 3457387))) (node (node (node (lf 1613957) (lf 1106004) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 1712209) (lf 1693419987324829752)) (node (node (lf 46731190509587) (lf 102266661453876) (lf 46731190509587) (lf 46731190509587)) (lf 8120639541) (lf 1585318752055656528) (lf 3162383)) (node (lf 10805829787) (lf 106115557187741) (lf 136904835916005) (lf 3522881)) (node (lf 127005338427555) (lf 15369609413) (lf 132507057823917) (lf 3539315))) (node (node (node (lf 368657) (lf 10201735192) (lf 368657) (lf 368657)) (lf 91880723694654925561987088) (lf 1777753) (lf 1711436585126035516)) (node (node (lf 86871620378758) (lf 131953878499386) (lf 86871620378758) (lf 86871620378758)) (lf 66524279021593) (lf 57731139264549) (lf 3522841)) (node (lf 106113677893785) (lf 532543) (lf 136905372803241) (lf 3342673)) (node (lf 6789194545579406164104) (lf 1044953874766004360) (lf 7584211023) (lf 3506557))) (node (node (node (lf 385041) (lf 15436226662) (lf 385041) (lf 385041)) (lf 417811) (lf 6241869909) (lf 141304224751857)) (node (node (lf 50031738740763) (lf 16643981396) (lf 50031738740763) (lf 50031738740763)) (lf 34638576115739) (lf 129757741613220) (lf 3375401)) (node (lf 29139809902627) (lf 35738356228129) (lf 130857723322538) (lf 3539297)) (node (lf 129205167022243) (lf 6241755205) (lf 1080995317913600174) (lf 12885426181)))) (node (node (node (node (lf 9518817198302440767492) (lf 1187975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 7449731143) (lf 9445818464107210014928)) (node (node (lf 1187977) (lf 138548666662936) (lf 1187977) (lf 1187977)) (lf 4228276263) (lf 778319) (lf 3514795)) (node (node (lf 14832378013) (lf 136355548954736) (lf 14832378013) (lf 14832378013)) (lf 35738221977645) (lf 1908841) (lf 3522871)) (node (lf 8412526040113757855876) (lf 4765294659) (lf 110016824881924623630434348) (lf 3342703))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (lf 12819226791) (lf 14027448525) (lf 140754200363224)) (node (node (lf 46732801155093) (lf 125356405981236) (lf 46732801155093) (lf 46732801155093)) (lf 3825541145) (lf 1585317652275527712) (lf 3293455)) (node (lf 12819095707) (lf 139100906021045) (lf 16175145191) (lf 3227973)) (node (lf 1035923583015338118) (lf 1695943) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 630829) (lf 12080783412) (lf 630829) (lf 630829)) (lf 106114751783081) (lf 8120901657) (lf 140754468831452)) (node (node (lf 84628054252200188107210760) (lf 12885639232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101716973658265) (lf 59930430971973) (lf 3277083)) (node (lf 2885984291) (lf 4228341807) (lf 1925227) (lf 3473749)) (node (lf 8560118009301034123400) (lf 58829979607107) (lf 7449960495) (lf 1089543))) (node (node (node (lf 9961593105864873607174) (lf 16107315312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538661834773) (lf 68725718605909) (lf 141304157634800)) (node (node (lf 102815008792731) (lf 15704342618) (lf 102815008792731) (lf 102815008792731)) (lf 11584834533905444192282) (lf 61029942616103) (lf 3522857)) (node (lf 55528357437477) (lf 11806208975238511067168) (lf 62129722712165) (lf 3424613)) (node (lf 4094009387) (lf 13758980293) (lf 62129856946281) (lf 737285)))) (node (node (node (node (lf 1089541) (lf 11275395112) (lf 1089541) (lf 1089541)) (lf 4228243499) (lf 14966989007) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 11274977320) (lf 1543675923) (lf 1543675923)) (lf 1396149973103820822) (lf 14966964382) (lf 3211529)) (node (lf 4228128799) (lf 68723839311901) (lf 66528037642343) (lf 3178813)) (node (lf 56628003282983) (lf 6644359235) (lf 132507057873069) (lf 3457393))) (node (node (node (lf 1368199) (lf 15704580202) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 51133264076821) (lf 1153058409375531192)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 6778806307) (lf 3277077)) (node (lf 8191210140627843104918) (lf 139101174472885) (lf 15638257833) (lf 3227975)) (node (lf 89462576903014139050622984) (lf 14564253893) (lf 9298240007368015970476) (lf 3539321))) (node (node (node (lf 1679505) (lf 12886089792) (lf 1679505) (lf 1679505)) (lf 8855234388183685070992) (lf 16711884953) (lf 139104060407996)) (node (node (lf 88520954912905) (lf 131954281152576) (lf 88520954912905) (lf 88520954912905)) (lf 136902151184553) (lf 13134550210374361710628) (lf 3457315)) (node (lf 3422871587) (lf 106115691405487) (lf 61030076801067) (lf 3391835)) (node (lf 58827831894059) (lf 15705145547) (lf 132507192090855) (lf 10200743941))) (node (node (node (lf 1302663) (lf 16912621692) (lf 1302663) (lf 1302663)) (lf 11363464596172608782356) (lf 6241820749) (lf 3162371)) (node (node (lf 1946378261) (lf 126459138850916) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 13208364209916567371846) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 141300197744801) (lf 59930565189709) (lf 3359079)) (node (lf 7315267629) (lf 14832771277) (lf 13577312605488510992432) (lf 15435874309)))) (node (node (node (node (lf 565253) (lf 12483354682) (lf 565253) (lf 565253)) (lf 7449600047) (lf 16040714443) (lf 2039929)) (node (node (lf 10109040946669330530323) (lf 128654135607336) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1515577) (lf 6376071249) (lf 3244301)) (node (lf 6375596059) (lf 95509714830349899919622172) (lf 62129454227497) (lf 3375425)) (node (lf 88859811084653856798556166) (lf 55531042021443) (lf 139104127639757) (lf 3391859))) (node (node (node (lf 9740061023700435124228) (lf 16644104312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605737) (lf 1531274456545656852) (lf 208915598770268)) (node (node (lf 1677910035) (lf 12482986042) (lf 1677910035) (lf 1677910035)) (lf 66524279119897) (lf 7181459523) (lf 3277079)) (node (lf 4362346525) (lf 139100905971869) (lf 16712016101) (lf 3293515)) (node (lf 89464347826477860678565896) (lf 972891882010476680) (lf 7584211051) (lf 3391869))) (node (node (node (lf 1679517) (lf 1187930) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 12765570287955624935450) (lf 901182)) (node (node (lf 7969822190145161576584) (lf 15301640276) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116994424494424216) (lf 129757943210180) (lf 3309861)) (node (lf 11476967587) (lf 105565935485086) (lf 13355938164155175485482) (lf 3408225)) (node (lf 102815948431523) (lf 7315497035) (lf 131407411994831) (lf 12080021509))) (node (node (node (lf 1695903) (lf 105563317338136) (lf 1695903) (lf 1695903)) (lf 103916265447573) (lf 8389369885) (lf 3227907)) (node (node (lf 4093878293) (lf 138553766936676) (lf 4093878293) (lf 4093878293)) (lf 35738222026797) (lf 13208364209916567142438) (lf 3391797)) (node (lf 125906229436579) (lf 141300197695665) (lf 68727060930661) (lf 3539303)) (node (lf 11879686315) (lf 15906611405) (lf 13577312604388730732592) (lf 16107044869))))) (node (node (node (node (node (lf 286739) (lf 16912523388) (lf 286739) (lf 286739)) (lf 12684992677) (lf 6375989323) (lf 141303419347153)) (node (node (lf 270353) (lf 128653061865496) (lf 270353) (lf 270353)) (lf 846777897163456660) (lf 16913244316) (lf 3416479)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 1071984270166769830) (lf 3408183)) (node (lf 8412490009117514285188) (lf 9445602264933595480224) (lf 68726792429645) (lf 3342701))) (node (node (node (lf 1105927) (lf 737287) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 7583965263) (lf 1693419987324829752)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 4362543145) (lf 1585318752055656480) (lf 3211535)) (node (lf 10805829783) (lf 139101174472891) (lf 15638257893) (lf 3547567)) (node (lf 783718705347707014) (lf 125358017388676) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 630801) (lf 11274616849) (lf 630801) (lf 630801)) (lf 91882494582086001678942224) (lf 8120901717) (lf 141304224653533)) (node (node (lf 1253401) (lf 136351925076026) (lf 1253401) (lf 1253401)) (lf 106115288703145) (lf 59930162520133) (lf 3162395)) (node (lf 725166411895472272) (lf 4362592303) (lf 16175145129) (lf 3375445)) (node (lf 8560118009301034123428) (lf 1663051) (lf 7584210991) (lf 3539325))) (node (node (node (lf 647185) (lf 15704342545) (lf 647185) (lf 647185)) (lf 3959840803) (lf 8389369947) (lf 141304224751809)) (node (node (lf 50031738707987) (lf 16912449620) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051498) (lf 1062977070777794724) (lf 3408169)) (node (lf 55528088969251) (lf 35738356162593) (lf 129758144315562) (lf 3309923)) (node (lf 837765199746654370) (lf 7315497029) (lf 1080995317645164718) (lf 12885991488)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 7449862223) (lf 9445818464107210014896)) (node (node (lf 1319057) (lf 98967321215016) (lf 1319057) (lf 1319057)) (lf 3422871575) (lf 778271) (lf 3547567)) (node (node (lf 12684861589) (lf 138554572243056) (lf 12684861589) (lf 12684861589)) (lf 35738221977629) (lf 62129454243941) (lf 3359035)) (node (lf 1368103) (lf 5033730115) (lf 132507057873125) (lf 3375473))) (node (node (node (lf 581639) (lf 15435874311) (lf 581639) (lf 581639)) (lf 16040452263) (lf 16174948559) (lf 140754200363192)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (lf 8120639529) (lf 6913040483) (lf 3326223)) (node (lf 14966579355) (lf 139100906021037) (lf 132506789404841) (lf 3293509)) (node (lf 1384489) (lf 15503843527) (lf 9298240007368016167116) (lf 3449251))) (node (node (node (lf 9887797121271134814212) (lf 12482723857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751766697) (lf 2040025) (lf 140754468831420)) (node (node (lf 84628054252200188107194376) (lf 125357211287616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280873) (lf 59930162274341) (lf 3178785)) (node (lf 3422855203) (lf 4228341791) (lf 61030211084387) (lf 3490133)) (node (lf 8560118009301034107016) (lf 12175256455500821782594) (lf 7449927759) (lf 1187845))) (node (node (node (lf 1302673) (lf 16643981329) (lf 1302673) (lf 1302673)) (lf 29140480991253) (lf 51133398294557) (lf 141304157634752)) (node (node (lf 10604478619) (lf 16107044954) (lf 10604478619) (lf 10604478619)) (lf 104466222637226) (lf 61029808365607) (lf 3195179)) (node (lf 55528894308389) (lf 11806208974138999439392) (lf 68727060930667) (lf 3457381)) (node (lf 7315234859) (lf 14832738507) (lf 62129856946257) (lf 1089626)))) (node (node (node (node (lf 73733) (lf 12080021511) (lf 73733) (lf 73733)) (lf 7449468971) (lf 16040730831) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 11275026472) (lf 1812111379) (lf 1812111379)) (lf 1396146674166186006) (lf 6376104025) (lf 3227913)) (node (lf 6375612447) (lf 68723570810925) (lf 62129454243881) (lf 3277117)) (node (lf 6912548903) (lf 1613893) (lf 139104127639781) (lf 3482023))) (node (node (node (lf 1630343) (lf 16107044871) (lf 1630343) (lf 1630343)) (lf 35737416622121) (lf 1531274456747122756) (lf 1153058409375531192)) (node (node (lf 85772108734596) (lf 138550545711156) (lf 85772108734596) (lf 85772108734596)) (lf 66524816023605) (lf 7181492323) (lf 3162391)) (node (lf 1318945) (lf 139101174472877) (lf 136905372803301) (lf 3342663)) (node (lf 89464347826477860678582308) (lf 13356277897) (lf 9298226494919463764140) (lf 3187075))) (node (node (node (lf 1286277) (lf 688145) (lf 1286277) (lf 1286277)) (lf 8855301943827497320592) (lf 52233044189259) (lf 1153060608667254972)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184537) (lf 13134568226422339960868) (lf 3178789)) (node (lf 6644129827) (lf 106115691405471) (lf 13355938164705535475786) (lf 3440987)) (node (lf 58827831861283) (lf 1679437) (lf 132507192090831) (lf 10201636888))) (node (node (node (lf 1433735) (lf 92369177608216) (lf 1433735) (lf 1433735)) (lf 11363446580124630417428) (lf 8389369941) (lf 3187075)) (node (node (lf 4093878299) (lf 128658162139236) (lf 4093878299) (lf 4093878299)) (lf 104466155389082) (lf 13208364209916567371814) (lf 3244337)) (node (lf 99517145063587) (lf 141300197728441) (lf 59930565189677) (lf 3408231)) (node (lf 4094009381) (lf 15906513101) (lf 111225344864161882050265136) (lf 15436128358)))) (node (node (node (node (lf 1122437) (lf 12885426183) (lf 1122437) (lf 1122437)) (lf 11879702699) (lf 14966972615) (lf 206716307046488)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 4362543157) (lf 6376071201) (lf 3260685)) (node (lf 4228112407) (lf 95509714816837451367415836) (lf 66527500738601) (lf 3408193)) (node (lf 96218610196643) (lf 55531042086981) (lf 139104127639725) (lf 3424627))) (node (node (node (lf 11342651529) (lf 16912449543) (lf 11342651529) (lf 11342651529)) (lf 62125695672361) (lf 12544200349672429617172) (lf 208915598770236)) (node (node (lf 2080579607) (lf 125356808634426) (lf 2080579607) (lf 2080579607)) (lf 35737953443865) (lf 7181459491) (lf 3408153)) (node (lf 4362346521) (lf 1564735) (lf 136904835899561) (lf 3342667)) (node (lf 101716168335525) (lf 1044949476048404616) (lf 7584211047) (lf 3416479))) (node (node (node (lf 1679533) (lf 15301640209) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 1558296054712582170) (lf 770110)) (node (node (lf 7969822190145161560200) (lf 15435874388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116998273120665752) (lf 129757943210148) (lf 3162407)) (node (lf 11476983971) (lf 105015844126878) (lf 131407546245323) (lf 3440993)) (node (lf 129205167038635) (lf 5436448837) (lf 131407411994799) (lf 12080685108))) (node (node (node (lf 1695919) (lf 10201235480) (lf 1695919) (lf 1695919)) (lf 103366442524836) (lf 68725718556749) (lf 3260675)) (node (node (lf 6241361941) (lf 128658296356966) (lf 6241361941) (lf 6241361941)) (lf 35738222026781) (lf 13208364209366475784230) (lf 3424565)) (node (lf 125905692598437) (lf 141300197630113) (lf 62129722662989) (lf 3359083)) (node (lf 11611234469) (lf 1695823) (lf 141303419363565) (lf 16107217008))))) (node (node (node (node (node (lf 548883) (lf 1187847) (lf 548883) (lf 548883)) (lf 15906218149) (lf 7449731147) (lf 141303419347121)) (node (node (lf 401425) (lf 131951596797976) (lf 401425) (lf 401425)) (lf 4228325415) (lf 1826911) (lf 3449251)) (node (node (lf 14832345243) (lf 136355146301546) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 127558852591782) (lf 3424567)) (node (lf 8412526037914533249156) (lf 9445602264933327044768) (lf 68726792429613) (lf 3285391))) (node (node (node (lf 73735) (lf 1106010) (lf 73735) (lf 73735)) (lf 12819226795) (lf 7583965261) (lf 141303956185305)) (node (node (lf 29139004497941) (lf 12080283700) (lf 29139004497941) (lf 29139004497941)) (lf 4362543129) (lf 1585318752055590944) (lf 3244303)) (node (lf 12819112095) (lf 103916399665325) (lf 128108608659625) (lf 3178821)) (node (lf 1035920284480454790) (lf 1630279) (lf 139104396091565) (lf 3375481))) (node (node (node (lf 368669) (lf 11275477032) (lf 368669) (lf 368669)) (lf 91882494649641645491191824) (lf 5973385241) (lf 141304224653501)) (node (node (lf 18143619768329) (lf 138550948364346) (lf 18143619768329) (lf 18143619768329)) (lf 106115288703129) (lf 59930162520101) (lf 3195163)) (node (lf 1335331) (lf 4362592287) (lf 16712016041) (lf 3391829)) (node (lf 8560081976655523119240) (lf 58829979623499) (lf 7449960551) (lf 3383707))) (node (node (node (lf 385031) (lf 15704662122) (lf 385031) (lf 385031)) (lf 1482805) (lf 6241869853) (lf 141304224686273)) (node (node (lf 10404224882845128286226) (lf 15301640282) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051482) (lf 1892455) (lf 3424553)) (node (lf 55528894275619) (lf 11806208975238779568176) (lf 130857655943338) (lf 3375461)) (node (lf 1053937981860438178) (lf 7315628109) (lf 1076488969238724782) (lf 688133)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 14027448523) (lf 8892402629997261095088)) (node (node (lf 1450129) (lf 102265856147496) (lf 1450129) (lf 1450129)) (lf 4228177943) (lf 6376087631) (lf 3383707)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 68723839311925) (lf 66527500755045) (lf 3391803)) (node (lf 2751782947) (lf 6644342851) (lf 139104396091627) (lf 3408241))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 16174948557) (lf 140754200232120)) (node (node (lf 83417800140907063963435012) (lf 128654940913716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120639513) (lf 7181475939) (lf 3522835)) (node (lf 12819095703) (lf 106115557138605) (lf 16712016103) (lf 3342661)) (node (lf 26940786663461) (lf 1892551) (lf 9298240007368016167084) (lf 3473785))) (node (node (node (lf 1286289) (lf 12483436602) (lf 1286289) (lf 1286289)) (lf 132504104607913) (lf 1777817) (lf 140754468700348)) (node (node (lf 88520954929301) (lf 126456722931776) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 13134568226422340206660) (lf 3211553)) (node (lf 6644080675) (lf 516143) (lf 61030211084363) (lf 3539285)) (node (lf 1400875) (lf 12175328513094859710530) (lf 7449927727) (lf 1089553))) (node (node (node (lf 1433745) (lf 16644186232) (lf 1433745) (lf 1433745)) (lf 33538661720085) (lf 68725718605901) (lf 141304157569216)) (node (node (lf 1286173) (lf 16643981402) (lf 1286173) (lf 1286173)) (lf 104466222637210) (lf 56631493189671) (lf 3309867)) (node (lf 55528894341157) (lf 141300197744825) (lf 62129722712109) (lf 3506533)) (node (lf 3288703013) (lf 15906480331) (lf 62129856716849) (lf 15301640197)))) (node (node (node (node (lf 172037) (lf 12080701492) (lf 172037) (lf 172037)) (lf 4228243495) (lf 13893198023) (lf 811059)) (node (node (lf 3422724115) (lf 125355600674856) (lf 3422724115) (lf 3422724115)) (lf 1396149973103722518) (lf 6376104017) (lf 3178765)) (node (lf 2080595991) (lf 68723570810909) (lf 66527500754985) (lf 3309885)) (node (lf 6912532515) (lf 46734412128323) (lf 130307900350669) (lf 3539313))) (node (node (node (lf 1122313) (lf 16107233392) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 1531274456747122708) (lf 2072701)) (node (node (lf 98966516703364) (lf 105565599039546) (lf 98966516703364) (lf 98966516703364)) (lf 31339638497305) (lf 6913024067) (lf 3211543)) (node (lf 2214846489) (lf 139101174472861) (lf 16175145189) (lf 3162443)) (node (lf 89464347826474012186542088) (lf 14027366537) (lf 1957999) (lf 3219847))) (node (node (node (lf 1679493) (lf 1187924) (lf 1679493) (lf 1679493)) (lf 434227) (lf 1558297154291458122) (lf 7449862207)) (node (node (lf 7969714099905612644488) (lf 138551351017536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 128108474179749) (lf 3195173)) (node (lf 87650737709102135901454371) (lf 105565935583406) (lf 13355938164705535475754) (lf 3318163)) (node (lf 10994520702001000833058) (lf 5167996997) (lf 132507192058063) (lf 11274616837))) (node (node (node (lf 1695879) (lf 98966247473176) (lf 1695879) (lf 1695879)) (lf 11363464594523139899412) (lf 6241820701) (lf 3195139)) (node (node (lf 4093911069) (lf 131956697071716) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 108202919607636519910162470) (lf 3309873)) (node (lf 125905424130211) (lf 141300197728433) (lf 68726792478797) (lf 3424615)) (node (lf 7315234853) (lf 14832738501) (lf 13577312605488510795824) (lf 15704342533)))) (node (node (node (node (lf 1220741) (lf 12886007872) (lf 1220741) (lf 1220741)) (lf 11879702695) (lf 16040845519) (lf 206716307046456)) (node (node (lf 29138736029715) (lf 136350717116456) (lf 29138736029715) (lf 29138736029715)) (lf 3825639465) (lf 6376005665) (lf 3293453)) (node (lf 6375596055) (lf 106115557187765) (lf 66528037642281) (lf 3440961)) (node (lf 127004935774371) (lf 11953868503918561476612) (lf 139104396091621) (lf 3473779))) (node (node (node (lf 6198790635083801870468) (lf 16912539772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446957) (lf 1777863) (lf 208915598639164)) (node (node (lf 10256524826167014998022) (lf 126456320278586) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524816023593) (lf 106993846205060452603936802) (lf 3424537)) (node (lf 87045020344130017658339344) (lf 4362592315) (lf 15638241449) (lf 3178833)) (node (lf 101716168335497) (lf 1044953874094915720) (lf 62129856897103) (lf 3441021))) (node (node (node (lf 918828892453732484) (lf 15302008932) (lf 918828892453732484) (lf 918828892453732484)) (lf 483379) (lf 1558297154224209946) (lf 7382745150)) (node (node (lf 1269787) (lf 15704342612) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 1062977070777794724) (lf 3211559)) (node (lf 93469629776035) (lf 1581121) (lf 131407546245291) (lf 3490145)) (node (lf 102816082649251) (lf 6241787981) (lf 1080995317913796814) (lf 12482723845))) (node (node (node (lf 927837191354318982) (lf 10201284632) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366442524820) (lf 68725718556701) (lf 3318163)) (node (node (lf 6241624093) (lf 131956831289446) (lf 6241624093) (lf 6241624093)) (lf 68723839311931) (lf 131407277777063) (lf 3506485)) (node (lf 125906229469349) (lf 7121298999747529801888) (lf 62129722662957) (lf 3391851)) (node (lf 15906218155) (lf 5436465223) (lf 132507192107185) (lf 16643981317))))) (node (node (node (node (node (lf 548899) (lf 1105937) (lf 548899) (lf 548899)) (lf 15906349229) (lf 6375989319) (lf 141303419314353)) (node (node (lf 663569) (lf 136349643374616) (lf 663569) (lf 663569)) (lf 4228325399) (lf 778331) (lf 3482023)) (node (node (lf 10805813397) (lf 138554169589866) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 130857387475110) (lf 3473719)) (node (lf 8412526040113556504708) (lf 9445602263833815416992) (lf 110016382146554406048989228) (lf 3309935))) (node (node (node (lf 188423) (lf 15301640199) (lf 188423) (lf 188423)) (lf 16040452267) (lf 12396716465226540220432) (lf 141303956054201)) (node (node (lf 46731190542357) (lf 12080332852) (lf 46731190542357) (lf 46731190542357)) (lf 8120705081) (lf 1585318751787155488) (lf 3260687)) (node (lf 10671579287) (lf 103916399665309) (lf 136905372803303) (lf 3195205)) (node (lf 1035923583082487942) (lf 1468216364241534982) (lf 139104127590605) (lf 3408249))) (node (node (node (lf 630813) (lf 12080021521) (lf 630813) (lf 630813)) (lf 91882494649641645356941328) (lf 66526426865689) (lf 139104127525053)) (node (node (lf 84628054252196339615170568) (lf 12885590080) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136902151184565) (lf 55531981545509) (lf 3244315)) (node (lf 2617548835) (lf 516155) (lf 9150666052579048063144) (lf 3424597)) (node (lf 8560118005452542083208) (lf 58829979639883) (lf 7449960527) (lf 1105925))) (node (node (node (lf 647199) (lf 16107044881) (lf 647199) (lf 647199)) (lf 33538661834789) (lf 51133398294605) (lf 141303956250817)) (node (node (lf 10404368998033204142098) (lf 15435874394) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584825526706189451290) (lf 61029942616163) (lf 3457321)) (node (lf 29140078370853) (lf 11806208975238779568160) (lf 1941613) (lf 3391845)) (node (lf 3020251173) (lf 14027432139) (lf 1974385) (lf 1089620)))) (node (node (node (node (lf 10872733828) (lf 11274616839) (lf 10872733828) (lf 10872733828)) (lf 7449485359) (lf 14027448519) (lf 9445818464107209818288)) (node (node (lf 1712273) (lf 105564391079976) (lf 1712273) (lf 1712273)) (lf 1396149973103820838) (lf 6376087583) (lf 3178761)) (node (lf 14832607389) (lf 68723839311917) (lf 57731273498665) (lf 3522875)) (node (lf 56627600613411) (lf 5033746499) (lf 132507057873101) (lf 3441009))) (node (node (node (lf 1237127) (lf 15704342535) (lf 1237127) (lf 1237127)) (lf 8781505959783715651750) (lf 1080978823360118928) (lf 136904768684216)) (node (node (lf 83418980732527781374738436) (lf 131953475846196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953542185) (lf 6778806339) (lf 3178773)) (node (lf 14966841503) (lf 106115557138589) (lf 136904835915945) (lf 3211591)) (node (lf 26940786647049) (lf 15503843527) (lf 8855504637150434525356) (lf 3506553))) (node (node (node (lf 1417361) (lf 12885426193) (lf 1417361) (lf 1417361)) (lf 7084346957107568115856) (lf 16711884953) (lf 1153060608667254972)) (node (node (lf 84122774184073) (lf 128655746220096) (lf 84122774184073) (lf 84122774184073)) (lf 106115288604825) (lf 13134568226422340206628) (lf 3277089)) (node (lf 2886000675) (lf 516127) (lf 61030076801099) (lf 3359067)) (node (lf 58827831877675) (lf 13826097355) (lf 110620845065368920025317422) (lf 1187973))) (node (node (node (lf 1695889) (lf 16912449553) (lf 1695889) (lf 1695889)) (lf 11363464596172608782372) (lf 68725718605853) (lf 141303889133760)) (node (node (lf 2214830107) (lf 16912449626) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 61029808136231) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 141300197744817) (lf 68726792478821) (lf 3539301)) (node (lf 4094042157) (lf 14027432133) (lf 13577312605488510992464) (lf 15301910628)))) (node (node (node (node (lf 303109) (lf 12482723847) (lf 303109) (lf 303109)) (lf 7449468967) (lf 14966972619) (lf 24831082546)) (node (node (lf 1812127763) (lf 126455112319016) (lf 1812127763) (lf 1812127763)) (lf 1396149972701069334) (lf 6376103969) (lf 3195149)) (node (lf 4228112411) (lf 95507501207548606221221916) (lf 66528037642341) (lf 3350935)) (node (lf 6912598055) (lf 55530505150531) (lf 130307900350637) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 16643981319) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62126769446959) (lf 1531272257522401300) (lf 68726792364093)) (node (node (lf 1237015) (lf 12482936890) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 6913024035) (lf 3227927)) (node (lf 2214830105) (lf 139100905971885) (lf 132506789388457) (lf 3195211)) (node (lf 89464347826477860678582280) (lf 1044953874766020804) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 1417373) (lf 737297) (lf 1417373) (lf 1417373)) (lf 3959857203) (lf 1558297154291458074) (lf 901214)) (node (node (lf 7969822186296669536392) (lf 737364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845361676440) (lf 130307497435301) (lf 3227941)) (node (lf 11208532131) (lf 105565935583390) (lf 13355929156955920744490) (lf 3375457)) (node (lf 10994736874783114616866) (lf 6241755211) (lf 132507192058031) (lf 11275378728))) (node (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 11363464596172608667668) (lf 8389369933) (lf 3219847)) (node (node (lf 6241394717) (lf 136354743648356) (lf 6241394717) (lf 6241394717)) (lf 35738222026805) (lf 13208337187768711561254) (lf 3375413)) (node (lf 99517413499043) (lf 141300197728417) (lf 68726792478765) (lf 3457383)) (node (lf 7315365933) (lf 15906480325) (lf 13577312605488242360368) (lf 15704563818)))) (node (node (node (node (lf 1351813) (lf 688135) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 8781650092566125297862) (lf 206716306915384)) (node (node (lf 46730922074131) (lf 138549740404776) (lf 46730922074131) (lf 46730922074131)) (lf 3825639449) (lf 6241853473) (lf 3326221)) (node (lf 6375858207) (lf 106115557187757) (lf 132506789404901) (lf 3473729)) (node (lf 127005338443943) (lf 11953940561512599404548) (lf 132507057823949) (lf 3506547))) (node (node (node (lf 237585) (lf 10200743953) (lf 237585) (lf 237585)) (lf 62126769446953) (lf 122060287819926) (lf 1711436585126035516)) (node (node (lf 10671562903) (lf 128655343566906) (lf 10671562903) (lf 10671562903)) (lf 66524816023577) (lf 1876069) (lf 3490073)) (node (lf 106113677910169) (lf 4362592315) (lf 16712081641) (lf 3211601)) (node (lf 101716168319113) (lf 1044953874766020744) (lf 62129856897071) (lf 3473789))) (node (node (node (lf 253969) (lf 15435874321) (lf 253969) (lf 253969)) (lf 417827) (lf 1810525) (lf 7382745150)) (node (node (lf 50031738724379) (lf 16107044948) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115755) (lf 127558718357668) (lf 3227943)) (node (lf 1351717) (lf 35738356260913) (lf 130857723322570) (lf 3514795)) (node (lf 129205167055019) (lf 7315529805) (lf 1080995317913796782) (lf 12483338298))) (node (node (node (lf 1187857) (lf 125354526933016) (lf 1187857) (lf 1187857)) (lf 101167217803412) (lf 16913244364) (lf 3326211)) (node (node (lf 10805813403) (lf 136354877866086) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 130857454854342) (lf 3522869)) (node (lf 125906229502117) (lf 9445602264933595545776) (lf 68727060930637) (lf 3441003)) (node (lf 11879686309) (lf 6376005711) (lf 141303419363505) (lf 16644087928))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c30d4a65854e1872531c19b038d29860ab827a94bf175427f4a5d8076036252bc18b0a0d29563fa856f0fd928964d387a6941b080c02e49a1868219623a5c2cd0c590a1e3fe874b050e1aac3e88451053218b24c4c64509b50a1e3fe874b053228344c487e10cce1fe4143852d134126263fe874b0532283415187d50a8226243fc4a0d8d561f44505c4510c5d280e3de86388e971d2c3fe49d58f8a1d923a5c9d50fb2005c00a825504e61bf4344874b003200543f28a57087127fe228863293af0d0432d49d58d561f44166844f0c5e28344eb49898a1214ec2978a030fda1fc414684ab0b7627544c449d78a1214e429689d713fd272e4e587f0940714bc4d049d78fe229543f649cb93121fb235dc17d0a6e136a355c6ab0d761ff415c8a0b1377005c00a8255137525fe0be85370b16136a200c3ff08011aae3ec897f0d55271e16189c68d57004c00a86bb0ffa0ab450586ab0fc2289406581330c3e1eb434386e71396275c32d49cb802e004c19d828d068e1f7418e8383070208c41618a0292ff1f644bf87e11396200433283310ff21f1c00889d70cb6195c19d83470b721f743fa8a5985d6078400749f1803200544f84a15863a09ea4e5c7d90fc2004c00a86bb0ffa0ab4505861f0f5e1a2435f80cb02661eb434386e70c6a005c33489d70cb6195c19d828d068e16d43ee831d14321f544e581b5142a1fc4514c50909fd2866161824d06f928564e58a1493af121c3f4497f8d761ff450586ab855a0054009861f0f5e1a2435f813b01951a0603486810d551aee35d844b053218bc2a282a90fa91aee2258a591416005c00a8a190fc2289c3ec82550d760a3413986f90d061b8c51446bb944e1f6412a8019002a004c4bf87e50df21bf434186890d761d2c06589d70875286652c8341143129665058a590fc2198c33388010ff2112c00c8017002a1f94239843b0e8e1d2c34286890f7a1bf431c85790fda14e431782c70fb2296e12a827294b3282c3f28019002a004c09d80cb0d761a0c3a2843b14af11843f44a55947a2622529c59f00b92946198864c8dd31a2c37446e58f561b92527c5450c5d2936523863c9313006400b89889497168c3094a498b46287a523c9230df529164918746948716ec25584f0948312ac27b4a3f895616ec28584f2947b28843714a3b8b9a196251cc3ad09fd28de2438a358b76195a519c22900f928c62938628945f122425384018802195a516c5cb0cad28ae3888318945318a44ffc017002614242a289fe944f0b1c3164a258d7e1a243d7861e94471eec37c497f802e00544bf862c94431eec3b34a1f8b4a017250ec0cb0f5e286e3af86be943318a429f852d13421fe250bc53f0c5128561d687f09427171427d47198e021f1438c4a0d831625c45064a118d0a1ea2361c7b30d85283e3d487ab0e3928363f8854503261f52505c4450fc9282632d840b0cb11b163da86c4940f15e42858968940b0cec32d4a0383621f52500c32905d927fe0da87d493fb170c32c49fb8f5a255c27949f985fa18f24fbc6870dcd27d62d4805c93e714bc168862a93e311cc21d49ef8b9627b6244865693d7121432b49e98c7a279e3d389e58f761ee24f1c5cd0cbd278600c8015086d277e163862a93bb112c31449db85a227662a289a493af125c32d49d58ece13cc4e9c6830ee52746243865a939714544e549cf875a27364e084fe9397005c009897592ea06d24c3c9870dcd2726242865a938f09341c349c58b6a14024e1c9b904dd27062da8658937f198c4dec5450c551bfe34586fe936f26dc3a249bb84e626e637c89b78d0626d63d3861e93670ccc02e49b18f4e1eec37c8272935f1a243a5476b8cc618b23a4c76b0f261d224d6c27313571d2c3af86fc93530b444d249a78f761d124d2c44b0c5d268e25985c509e126863f8899f8b7619624cec2c313370c744cc4991895626424ccc17d04f5265e2bc87ec932b13c44c9c96b0f49264600c801709a2256c310498f8bee26363d487ab0f1d262e231863c931312ac26849878f261eb236fc7a30dbd2616171870b8d1a1c2a4c1c2571303005c00a827292eb25d4373497f858e09cc3ec497d8b26192a4bdc2c70cce18aa4bcc3ad0a091cc63d1873092ef12cc30b49758d0e1eb4310495992b21be24b9c331070d25c61d6852d0a0925be12b830304dd25b637b896b8f8a1dc24b4c4ab099d259e2bf8581009525761f5895c92cb137c26d83f70b4201724b1c4ad0ad215524b0c19d0a5e14124afc5d10ac91dee3e2877a8dc31dc43e286e092bb0fb4324495b8ece25663dd87a68e0f1c1c4abc7930eed25560ca8197125324a40044953813610d24a8c09b04e5253e343876a929b064c147494b8cea002249ec00902da24f24a4c5610aca081c1f6805c928f1a8c4a2c04b128719dc34b49418ce2002249fc009127b012c33887b30d2924ee14789398f4a24de3e28700926b145c26749338d421ecc39e45998b36166402e4931863a0bb2497c3470cb124b62bc892b861a18ea494c0690cea1ed435149278d4601a2492c63912471a143de49218f2e1f143d2491f833a141248ec5110c39246e28b861c92330a9c30f49178a22186a48ac8ab0a2222ba489c8db0a22237a488c2a1054e228a487c90f11ee23fc2858908921f243c478851111e9243e286851711f9) (q (ReplayFast.packedGroup 6 0x1ddc26785f109e6057c118818b03812cee09080ff02852ce61d0805c966f15043154b358a7618aa3c5cb2b0bde1dc63c587708c6315143184b3390aa1f9c1c2837d0cca0bd4190831f11c618ec02e8567085a1832598c3a109b12cbe17982eb02062522529c2990542229418e837c8b5b159c2fc45a18b42294a2d5c5ab00b616b2300c10d0ca219343008b26965b090403486a10ddd2cae25585bb09e52ca612e834705c92c9e02c80570b5d0d5e1d5850486ab0d5c03b8354964b1ef43ad84790c7a03d42514b2392b209ba590c50d0c3a264c27b4b1f84fe09ec08580b2963b22fc17e88ce963705d40074b1985462c5e12e833d051d2c563cc8616962705d426d4a33806228ca588c4ab095a23ea350c7b30d412bc62bc88690a522bc2587c25704dd1d26219874909a11c1e383828e961b15bc31c47478f561d1a577c5ef15de1e323b4c7ab0ed11af63d586bc96170d045854a278cce289a585c25514fa0a6c5834ad18af2290c568863895af0cec56b4b09896617144a34b078f7a1c1414847098e461c22582c34705212c0e054843a960317b41b44aff8af218e257ec5b50ac12bee167837c95df1eec5774af9958e215257bc5b710c91b66046808b0db12bd624389d695e714b43174af1811e02342b3856f0c1a17444324aef8f7218e2576c4870cad2bae3c9879095d3186c573ca2508652b9629184d895c705f429284de95c315a456f4973811a022c163897295bf12b426746a58d4a01a24cac9950c352b7628f84d88ebf0d1c32d475d8ebe1d7256dc56b0c712b664f3864095af02dc1484ad5860618f2569c91b0af22492568c96b0f6d1e2e3e2878a959f249430e4acd84aa09ba565c5670c952b260b5896893ab2754380405180a20134240474b889e1d2a563c4430c352b160be81ca958719844eec53f13b92b060478089157f0eb4296844b077d2af62218916957702a41394ab98956251a4e9c1930c2e13cc4e987988e0b1eac38247758f561dd255bc52d0c5126de4db8434956b111c0548a830c412ace19f865a9563111c15f861e955f0bd431e4aad847e06da555c5b50c192aa6165862a94d329a42674aa792b6133a490c61712421882550c33f0cb12a6e2dc865695330ab430f4a89867e27424a5c08d0112142428d81cb10891c861b3868b8d161c824a3c19309e5248e1a0828e8143028454c46bf811a022c036806b06b60e12341c9230ed1028622080a10d061e9c35f47458a1a186a36cc33b068e0e0c191884c8d7f057c35f868d10891afe04680890c3614240e582990c3d1a3628d861a814311343dc886510aa028443885b38ade06be2398638814301343e780b310ca1d9c225886d0142211442a88410e8a110428d867702d621240b1816902be0a0442c81af08c216cc1cc84328d13159c328468582760cfc1b341af85ea0cc40d788508cef12b42b8839b099906be160813b0c461ea43d786850d121c7435f836b035e032a339c56f0c7516ce40287cb00fe027c053893e81432a6405088610ece057c432808d011201b402786730cee07140c5819d03ca072c43284bf0ece19dc33e886905321104047808d00da01ac028804f0c3e1e9434687010db221441ac8341051e196412e85b5109a183430885b30e57191417546d98f3212b4161884904aa185a33ec4ad0ad2145c2664677895a142429584cd0ad221a2339c0a1072619cc43046758f6a19d2339c08f011214c41d683ba8ce319dc1cc894a8c4f251c03444f59512155a1fec1f303da0daa050c865095a13d443485690b6e142c0d5876702be110440287cb011a022403f84cd089621b430d87a50f521ebc34686850d121dc43c786bf09e613c42f785f10316051c1c483db07fa07b40e080a1053221240b782c90da61b5436c88410ce619dc33e8a9b0ce21a44395800900720e7404f80c681431d1437c88050f960234044807f0c361e943d4868d0d0a1dc43c784f309e217bc0c5838907b60ff40e082990c4e19dc33a86970e4e0024025839d04b6028413880fd0869189e402872f074d189612a829089eb057c43284ad08822a8427a86250c4e21b430d87a50d1a1dc42e2808d011213cc0c5854303892a962e289a08c4b12b4220808d011207040e5818b0c4a21b430d87a50d1a1dc454f4a7b8596072a27ac4e5011e0234037806d154213d42b38a7a954702941384aa18a1a2a6227ac76702be219425684cd072613d254fc5c509e52a7617b8366953720143e5807f017202ec4aa44f58882023c04680890a8618440e283bb039616d40c583a5053213d43b8868d0f4a188454cc44b10d92a5e159825705ee09ba54ac46108652a4e29884fe8d2b1a540254a9186761962547c30d05662a06540863c924b24943d44a8d815210d2545c2b90c3d2a2610981d4950f196419d82ea928319cc4a04a85924a1d1a541c7af135e10d2540c7bd14ff1a143d4861e94cf18e453387b894fb0c3431e4a7b8bca183a53cc4cd124a1da23c3c0690b9e1aa43aa878683a7073c0e9845708aa037c07183c9078a24fa39ac7b30e6929de1f483a294eb12ac25688ff0ba224124d9c335136529ce2eb81a10a01297e1d78a5e94e30fd41d14a6f89be1fba536c48711d91b9e198827c8d0f1b9c34387ad0c39287e08483f9143d29ae126837e94b7005c00a8a5a94d3256c30d4a678d06) (ReplayFast.packedGroup 6 0x1b521bbc7bb0ef902960528509104221543f383770bd2093412588df0d46238428b88d90b72237452c83210c6117a605283770b6a1424300832110aa1f9c18f805d167e237c2f4831d114a0c8c471825505ea1a8c47082a10a2e23641d085b90c7623743de85950f56138c37d8a708d470b444de460186ee0dfc167870086ef029428488550fce2b2c46f824d0cce2384300832106e60ddc18f8a5300ba23842da88550fce2ccc21687bd0c1a1eac5a983f70f52237430f85c50882236c1d683b68d2f2d2c2e380690d461ed434b8b490aee15d402546018b6a029428488210fce2c6c30088da96372b2c46f866711c2093405285090a1a2c6c46c46018a0218040074b598b2a157c1f484d8959702942848aca81b303643d34b57820a0bb25aac12105d904ae09582ec943f192c50f864c96a7163c2c8805c96a3166432541db83b60baa350c6a100d12d3e0fe81e4969b07d41374b4b88f20c5431e4b498c7618e418a831308ee012a5a3c219042e0a3a5a2c34f1687122c32d469d80961d5434e4b418ad618ea59fc60b07e6184259ec44f0c592ce62438a9a965711dc31c4b15890e235a380c8550e010de625588d8814b1b5405282d111c20b3c43d82c3114a0de412a85b5162a236c549c3ad15252c562da85c50b76237446f824d0a86182c2c5844911b2186c2558a4f8f4e259e3dd8b148ceb19d4004470192ce0e0a1bcc0a506f20dcc38088d90a7a1b542da8acb11be293c58dc5b5104221543f385c511ba162c2b081db0c1a077c216842b00ba01f407482ec9287090402589430de11c0638080a505320b4447082c3114a18743d387bb0f32095436a85b5149e12ac30b4acb8b6a16ec527ca3911b5266e106820b051d1c062a188df0a621c0446d47b985ea0baa3c8c2f5013609c2393c7b50e4d1dde191864a8df305640c346f38076034a318c05d0b2a2cc2300c15b05d5048e231863881b31eec3dc863a814b20843f380a511b60eb4298891f001d02960d588530fca207c42a87e70246180425f853d1336269445288e104aa0a8406c861d0f4e1eb43dd87930f721be43c8863106fe0e04118824d0496237c2dd85f10bee159c21086f310f6029432588e2814b0a8430e87ad0f261ddc2dd878b0f221e9c3dd86f904aa19641a7834d01491e2e0ca84b709e51bce29e844d0076050459c83c08c6321543f382f506460c8418f826f11c601740af83a10c76159c27140d981b2093438088de81b314f44cd88a504aa269447082a10c3a1e9c3dd86f901b221543f386f311be18c417a8321063e09bc2d0805d02be13761d084dc8de7269442a86f30bce19a206cc44d0076035c06c809b06f609cc0af81ca8c0321543f388d90c0221ec3c589bd11c20ab4527861d11be1e9c12685430f760dfc3dc82f506460c8418f88e300ba10b431d85670c25293e43d82ad0b7618743d387ad0f761e4c3dc8791167e238c191837f04622b2c2f8496796760bb23c5c60113b2238438088df049a1e2a4a8c4871267171432b478b90f6237c33288e3055a18743d387bb0f72215431882f50c7a1d9e23188d68e53109c49980688e0316ec36a46f3864618c236acaed11ad193e0f082ea8c630bb459d837c8c03236409187e7089a00ec06c813f0c02193c47186310f162382300c44d00760364272882106f60ddc30085430392072c0ab81a904460baa300c44d0076035c06c8107149e23841bd813f06ba214c3f288df0c02246c15088a501d624c2300c5bb095606ac3d387ad167a1eec3c9857b0afa1d9c3c887771656290c0c58197074a07040af84d107260e241ce83b90e5210843d185f70de60902091c1ab1042214c3f2881f0fce02dc09184bf0a7a266c4528255134a238430082a10c3a1e9c3d687a50f761e4c3e286f90f221c041488293069e0d340c5819512a221ec5a088e3163608c4052824d11bd02962dd85f10bee160420080690d461ed434b86d512ce05c4052827296370dfc0e182f514e3057c13749518a7a00ec58d81c68c0314f44d288e11336229412a80b712a221ec14f861d0f4e1e943dd87c50df21c04149818b0c022084060812705d925464cd88a50a7a113401d862f11c20a8430e82550f4e1e943dd87c50df21c04149818b0392071c1bd815f12a2036a300c2f506ea2d0a091c82110aa236425589d911c21804538887b055a18743d387ad0f761e4c3dc87911682238c5a388df049a2d141bf81230642050a5a3c5bb167d2d061918b4107012cfe2bc85f10c7608c417a837e94e3180446c89d911c21f9c05f803b0c9e238c3c5c78b11be09342a1837f0396072418e831f02ae061a327c03b089a208442a87e706460dfc1c082490496050403e805d075210a41dc8a7107ee193a3c5c5790f15180646c89d911c212ac410860110f60ab459f88df16822d162a1824d0c3a1eb43c987770f4e1eec37c87b916660df42da82f5063a13cc32c88a503160a245a1c26f02be070a5a0c12301812cfe470887b055a18743d687930eee1e9c3dd8799095616ec59586590512185a300c8210fce00ec30088df049a150c0e581c902ae003a3c5c5bb167a196432b891b0c360a1424c878a8c03276459f88e3064600ec22680bf10421f9c17582ed001e07840ad815901d6071c300814101b52cfe2f386350cd12cf625587a70f5a1eec3c987670f22))) (q (q (ReplayFast.packedGroup 6 0x1a545cc83950cf22efe05189b6872b0e542194b6b85222d1c5b580bc977b14d43054bbb8d961b343508b99177310042504bb78886187a55bc44b156d2ed62dd88cc976723d42dc88f2967b0b4c59e4bb188a22ada5d7c4b90d512eb612b8301015609c25d5c55507b215620c0c4df09b2055c0c042e78d8a1bac0eb82e71753024c0734ba78a3e136a5cac16b09562b242e68b94974b05ac2694ba3921616ec480414d829a2e865c788a6973f148c26f4b9d896a12dc4944b9b8ba213fa5b8c5b9125d201e2e486588c5b08c42fb414d84ae2e4431682b70ebe121c245848911ae1fa4411885711de2dc422188e50c3e1e9c3d789a714461d7440389270d4a1a84365896716f62e645468433086a0e3405580a3128a19e41ed814d09522a5c09e4b9988ea11c44a24b7b856e0bfe12b82fe96e3110c30c8b7096cb055c0d1462d8ebe121c46b88ed0c5a2e6254ec5bb125d201e1a486590b6a17245bd88e88c5b121c42b88230fd21224245825702d62a745cd887d089e18b414c82d3125e23241a3880705ee1bdc49b870b0d4e0a445a382e5095e12c449380970ce92a760b5848710ae208c3f48493092e2e7443e844f0c5a0a641698b6511920d1c38d8a9c973b05ac12b82b5015209cc37b86a70956112c55b88e6935726ac21d4b9b856a26b605489ad15192e664728b8388962e0a546c44515192e5e5ad861c972b134449383e3128916262c4804b0f052e4e559888e9723224c5c7c4870ebd2e3642f882b0c4d2e2e25c8966831f06440c789289713148c32b8b878b6a28e25c2c4df09b20606102818085ff0bfc0b3826e970714e43144b81856e187a5bdc5930abe1924325895d16f52dfe1a38b5296fb164c324864b09b20fd45bdc10f09012de6230843496ef14cc26d4b7586960d24313445d812e11725b9c0870106129a42cc859001a1d425b8c7e91046215c44988ed02d60adc30f8b650f4d00261cf80090e592dbe12b896696db192432683350b312dae35b86a496d304f433f86ce96cf17b42134b6584ae269c511896704e62c3c25784b10156028c17f89410d2a2d8e2388b61873610ca5afc4ab12cd2d762518a2f08e2189a5adc2ab0542222a403c2f7100d2d4e12e828e9693104420d83be953f07845974a71884a108c3134a4393ce19ca4c8c2ad055621ca41ec1e116a6158241cc52909fd20d63af88be906312cc54f48298ebe20a2416c5b70aa520a64eb88b4904b12b426648199032240c2b788f49043146428e88f6903b0a8c1528872903315ac2bc88f2902b112443f481183f21582406c4630ea11f1e0ac87c69013147430e480784ae0abc0b5826e90070cf415183648fd714e431747cf82760aec1b547c783f606023e2c16912d11eee3328a708f6b142c52147b38a1a2642007c7fb001d1eae3f387b28f471f8c3d547a190061e8a3cfc7ff0f411e763fb879e8f371f6c3ce47978fa61e6a3c9c7f30f2d1e163f787928ec71f5c3c247558fbe1d8a3a8c7eb0ea91d3e3e787508e2f1f343a7402d803600b2011c7c900451be6008871684a7007c37c407d8436094a01ec01b007900de04080368073020401c4037804a00da01cc02500710036006807c801f20d400747b39042003a3d5c81d001d1e8e41e800e8f4320e4007479f9062003a3cec815001d1e6e406800e8f2f20b400747939052003a3c2c811001d1d8e40c800e8eab209400747519012003a3a7c807001d01ce039800e80e301c400740338066003a018c031001d00b6016800e8047008c00747178f8e003a03ac075001d00be017800e80971c5c02540098e2e0022034c75500d11ce63aa87388d371e1434d467f8f0a19fa33dc7850cf519e63d186788daf1e8c36b46b78f461ada349c7a30d251cde3da87368dd71ed437546db8f661b6a359c7b30d651aa63d586a88e471eec3a8470d8f761c32353c7c50d4d1c3e3e2874e81331c8c04c46d18e461c3a360c7230d8105563c981548c2f1e8430b46ad8f3e185a354c79b0c2d1a9e3cb86168d3f1e7430b44bd8ec612f20aac6d102a90266356809880d31aa4034469b8d4e01a2025c69f00951a6634c804a8cff1a6c02540098cfe002233dc67b001119e633c800895a3142c56849558052255250fc08b143d2ad615c8ab4964312ac5904a138966284a564c50f159126ee15089ba817b009c05e4245810a0912121c0850485091e0428246827b020c09e40af802a02ba120c085048105be00b816e82e3005c0b84199805206621d3c02b074d0e7e00c839e873b00641ce4037802600da213c087084d00e60098038815b00540564b3f8a72269237cc1fb0df12cee3318776966b0b1c50a4253811a094a4b9c66312e510be047842e8167007405940b5803a02d2128c08d04a1093e046824e807b00b401e41438116050a060c02f0181069e01881a6834700c40d14189803e06220d2c031034906a601881a8874700841d14187803e061a0c1c01f0305061600f81848303007c0c04b3381162cea53bc02114ed2c6e29d862e84a707e41294b158b7219624bbc3af0a0d1e663dd879912ed2b2e2c6864a94e30c8c50f838694b305041c34a538c16104c30940a5814a0cec3d4cb150cb51e063c987808efb036430f4701869a196237dc03b01b515762ae84da8d471654271463185a22cd2300c26f0bd31eac37d40a5814a) (ReplayFast.packedGroup 6 0xc4c568c5850c75253e258825912cd1cce2bc84ab0a1616ec32b873309e22b443ba878f092a17ba399c5bb0cb212ac399878f0eea28fc14486a88ee300ac62c47338b76195c203802b0cb21dc408f850b095615e461285ef0d021ccc62d84cd129e1efc24a863898b7101c1c483a698b3251462947718b76142c2bc8215041a28fc3b885f098af24dc3538291051e12d405c80bb12a931561628a1498a7101c628c11f124d313e14882150525313629e803b0779312e28d861c989300340174c47891a28b2622c5d10a01310e28a861c9883123432b4a8b888e02a4545895992b209c20f3c14903ce075a61fc51711291bf605480c6850f0054009828713021bf43e84c3d8af217ba61dc46d08de2dd261cc7b70e1e1152368c6d10f8530de4d786ac986b0cfc4cf4c33933e239a618c51915c119c605c8670985f171432c4ae182d62b82616c657153616ec47d4c2b96e22262614c94f0d3d309e0b581b4984b021c04285f693eb0d244fe45a78b4e27d2611cbc102d6216a610c1b9036a082c1224c1f80961d0260ec39b0af62e9260dc56909993066293862e982f30446098695182b11dc2bf8638982711e4183863c98230c14607c5810c7530364e08152981706dc0da81ed048930262bb863a980f148426d4c05857604ec1b44ba1808a2e82601c5930a462fbe5f7856097b71a4c34c49838942044c25447a9812202f20b0c5e904e1053622887ea80cb15fc2f7404580ca095c0a6816106060114421880f112211cc56a87bd0f6e17a4385834713a20b94171865b1412196408c8213124e1b145ed87a91136199c14d888e8f5316d42dd82e7112d01160b0834713a20c0c12b865b091612243d4847315aa1ef438286591306215c12b87b70e160b8c10980690d361bb43648044948f291c56a4bfd948e09c217bc08714e10586032814d02c2227c17b8b93890e224a17bc66317250586032814d02c20bdc46a8ab317ef121c4774b0f85a6300217fc18b147d0bde333890b068e19642da85bb12020b9e2968a3882c3095c331866117ee2ff419f82f7055e08fc1b2871d0e3617a43868271161e0bfc172865b0cb2282407881610232121c2e185b91046215c1738926980311445794bff8e1e1d5a5fec2dd11922fee243882897ef23ac54488d097d7103c217406580ca2fdc44e829d17d52fe62c584d897d70d1c5f588e097ef2d6c0328bf5068e1ea25fac473176e279c56a4bf389c21f1c2b14bef8f8e136a5e5c51f0b3a136a06fc46501bd2eb648284ad11ed037e06f84568d9f04f434d86ce8d8f14540c9861d12722d4a0a9c523147101960a6875f090e122c24487e91046215c44988ef11ae23b4221806502a62e045d686c70f5e0d2419f8bef0eba1a6c4648b990d9e199409e88eb14e212a2551c5930ca12a5e1f2894480cb12242458bcb069201924c1c02700520a5a363c2b708862e043d38a2313062a5c363430182c209ca15ac59309c109b612b8301154501960548445056a1224245825715162f2c3d38065144609b41394bcb8152111415a82571516054c3d387af134e288c50d898304e605845e58027004a031a5f8c18b16bb1eb44ab84f88d8f0adc5ae86c6975b0adc30f89591759054e15b8152829b05345d041eb860a18ec0f582e297df0d2c1a489268f8b16143e24b0584ba2c124c2c33f13092fb632d8349069618f431c84a117720c141ef8626972314540c9893b927618724c2c2fd02760d9a424c849001a1e6a0a6cb91053a05323b3c4730ecd05365c8814d04ae0c0c1a389d10fd2208c42b88d708e62b543db870b05c6196432d8a090426122c4c24beb88e62b543de8a11176e29b6536865a822b236c2dd88de81cf045404b80e697d312ac28784d097cf00343b14be5801a1e7a5f1c44915152f8621384a6937325144dc892697bf14d426f4b7b8b8a23fa4dcc4891772100423b8b69094d1aae00a80130d56031a37ec6fd1436031a0a9c9b916f5011612b87bd0f6e17a4354870b05ca0b8c0a9855103ae01140b380e7014609d24c2c25706061a6c35086c917be2b5431d847b08fa1a5417f81eb130a1bda5efc2570f7a1edc2f4870b17b60b925eec55103ad2f6e12b8bad04e2028c0734bd9814610d25dcc48917710e563508395124d2f5e25688ac97ab22bc2dd88aa97a722b42dc88ae97a316d44974bcf8a5228e25e6c09105212f2e22186a1124e2e644db80a7013e0e5634a83950ce92f261d685068ce32f1435384d104c619c25e2c4b1095e19d25e1cb9915192eee1c984de952f09b454b4b5d8886187c3d38a2305fe2eb43d7875d02c209b45e1834b069219542218bbb027a2d72363c2570886187c3d38a2304e602a405182ff175a26043d7875d0f5a27dc38686590cb6122c24486c7071a1a84493868f0d961bbc34a86c5173204f407384a905d210940a78037048a06c2363c20f0426085c0d882e901ce1b1c34980369783020404281b8897b083c10b81b2871b110c30f87a7134e2f02136c4430c3e196c244848b0cb21e9c5118bad0e1a269c0b0801704ae2f1438689a702ce05840b5801704ae11c45cc869d124e259c2e485cd042612f41c682e304da10da5e2cbbf178a10cc5e3c38d12cd2f1633d86790d921a94073821305d12f0e221861f0f4e288c5d689a70cae1964245848906922f0635086a5124e)) (q (ReplayFast.packedGroup 6 0x1e94391845708aa196c32b854f05c21a9a1b7c00b0ace164c2cd874f0b321634007836f0f462684005858d001e16d4018803318ed329e13e82810596060a1b7c33906de1e7c163866318e71934086827c86df1e1428b8c7300161e1428b803100661e9c510836f0eaa329649785b518ef16ec283879286df0ce41b782c303060a0408681010c9a0db4500436f80160ce43c28031005a09f450a810d0202057c0c1864d140225a41b787930a620722639cac70f552a1e0058073169e2a1a5f5c2e9029f053c0cc493d87360e6449e44bd832212f42794a4782d2058c49f4a25944a10da319c5410c6525be523896e974b16145cfc30f0c7528c628d862286130c240b682768fff16ec2fb47fb891e196a3fbc3a907751fce2398a8c8fdf0d1431341138cc618aa088c1110226196a3f1c63b13ca1c6a3efc5bb09f11f6e2dd85f08faf14f4271420b842a082a0a8c151028e09ba105c20b06c91f4e13089668f9b12a41ff84268f930ca4140479b88d218f2392c66114611b0e234843483db0c2413781ed06c900462398a7c8017002c00887e30682325a301c40709e114be116835883bf17a4382868b04de0a3c0d68055861a0d92029c61f141e0d9a010c4af0cf1007e297862e803b0e6433c401b890e1d42008c7df0016006c3d0832300221ffc331864d00a60154240401b80161eac00887ff003a002c220801b0fde077c22287968037008400d801f0a72180a00ec01f00221ffc00e87ef0042006c29c844b0c07138c1e086290c062faa1cec2d3167d007600887ff003a1f4c0efc2d30016114404c800f17d61ccc63940998cce14fc319401d8016007c3ef80110ffe2cd43cd801d0fe60e743b1852d03be159c2bc856f0ff61e742e880990ac1077e12a829f015205ac0ef8272873b02a400582d10a5e31dc007857908e618e43de87470869077e2f487bd035d007639987fb003a1f5c168854118ed007625580a9053e09540b582730d4e1bda008c7df003a007c00887db063a0a02093c5b912c502660ef85d103461402008c7df0016049c3b180990fde0e7400887a089c3171c35040118042007c0088b9f0fe5004615086c30c3a1e9449b87ad12ae1e9c4f282550f9a00840058011003e064c1478831069a1e7427085670b1618e431d800f062a0c4c2dd8c630cae13e41ee87708d87008400f850909bd0e7612a800b0ec602643f780210016007c27084df0b3a164c284800f0fee16dc29187f281330b7400580990f420c8c361871102d6146c150825506ba18743d387ad1442288c4fb827304de03e418c804903de07dc0dc8c79174a12bc392868f006e02a41ce46c3801605ac28d82a104aa1f24008861d0f4e288c139826f0d8631e425884af1282028c3d546c381f2002c3d0835d0f9a00442b381f706321c5434e857b0ff610c6332864a813305ac28d82a104aa0b743e680110c3a1e9c3d287b114422794511893718b209cc13783150fce1a543618c9b08620274072809899370d3c1488a6f823a196a3f3c583174a130e1f086388863146c21884c28c6f024c07244c3854218743d389e504aa18e400587ab0886130a218c2a102d6095428d861d0f4e288c137831504e6279462c87af0eba1e9449b8a2106ba1f343e48011086218dc63c8ba5096212bc1f089410122313c4dc409984aa1f240088967129e12bc4a080b9013a0262093c12714de1f9a607c313181d321e1a780bb052129be005880c8fcf049c53787e708921f4c2a18c9a8fcf29bc15082550f9a1f24008861f0f4e1e943d789e5126e1d7431e863916962d145dc83130ace1f9c3f78583190d29be150800b001e2b4c3f78021003e14f426f47e78042007c29b84e2824f0a843ef800b0f420c8c093879714de1fec33287e7088e02a4326845f136d328621384a894df002c16e835d14de1eaa545c4870cb6115c19d80dd05d929be1508a6f0c3a1e9c51189a704aa02a4545827303e63282651c0390195328605484470f9a004455a843701fa0f8464fc319193b19fc38941278542002c1678c9d001e049c537861c824f0b3c00e801b024e113406b4c9d8fbe0c8c00d800b003e093463b8a6b038214ac1a881a894d7199453541278f4a24dc3ef83230542095402980b705220cec176812701d5326e1678c76993311ec31c4431801610c43d547df8fbe0d1c0058c9793a21d4264ac38b0795324e4f38bb6992319fc389831694df1424010801f0a2e29ba570c51915c1323e527861c93f7064c15589fb10113236198828093a70c7417545b78b6e12cc4e94221844209425a1c34b1685322e15c8a8a991317044f6419f833e09241174925924a187a643c945190b249c641c34d168e1962640c9e5098618e263fc5d1179d130e4d38967098610ca63ec273099610ea63dc427026e12a263bc01b003e31da63cc51b02d62a9e553861c98ef09340e54c75895e12c44a04803847e200a639c52d0fe52fae010801b00aa0ef45f583c098e314b42804c6f87360e6449f4c6d88e618f2635c6a70f6d19062c2830f0c812b7e0b68ade98d3165c2ca805c941b192c32484db021e2832633c4611519319608282f098c717bc4c6861c98c30bb41788225169d317e0be84da98530c34157816b18b92c1e1a08255160e24aa570c4ad18522b8262ec7690bd2133c62dc61504dd24f60b2893c98b3) (ReplayFast.packedGroup 6 0x18444368cf910a212fc02785090a3621141678cf71295037606e885488b30c1456840dd8c2221b422184d310e211cc533886919f22144046808b0ce20c74344837d14320a64422861f0a361e9c3d689e50e46255c31c8b0d0ace219449880dd0abe16d42e88ab910c1037606e806d00d601bc1e1845910b11a26036806b00de0cec32d848710b119c626988710c2221b44268b43088611cc533886919f22144046808b00da01ac497875f06b616d4244867105320df417a863d0f7a28443a28cf28ce30d1c12e84730c2221b4221880500fe1f2c30f87a70f4a279438689370c72304c0f58b470b06189a269ccf910a20144198865119f22144198867109a6013405982808ce333e442885670c2221b442a844301160cc4046868906fa0a6430f87a5126e1e9c51083830cca21a428b82c309a6210425f880500fe013c3e5815f030629a40ac861505d62d14426892f068e27d42e082910ce2249a344c4d319f221441988051009a29441b680b304f9134e42a8cf910a20cc4028861110da023404582c5070e1994434851704f6057c344861110da110c30d87a71442023c04484d312d20e4c430844d075a0ee236cc0510d11184630888548d7f199c4ee46118c222b04430461199f22144036806b00de1844548887112e6212436c88690a161afc14c82d105a62114420819304aa05ac4b646bf99f2214454888710cc6023404586be8db301bc036806b19f22144548887112e6212433186d90c22023404587070d7f0e1c19186be8e0f0a6416888451976095428787071a012a463088cf910a201b4035806f0e6621a43338a9105320b1c16882d310922114420825502d632ec287896d957625b46804a91811a022c54883848c2333e4428808f011a16d42dd88690cce1842685c1f103ee0daa684c3e507be12a2683c1ef048534162458d03868a196a67bccf7030d340625584f299ff055c0c14cfd857a312a67dc57d0d29184629f861099f301ac036806f15ea216267bc08d0112072c0ab81c899eb072c0e48157030d33ce5e7886099e316343244cef8b8617da676c0f706cd33ae237846d128933a61888ce788fa18f2672c08b01120134671c0b501b533861538294964708dc5914cdf88aa18e41e185670abd33762e1870099b70c3c2c0877c99b3160431d81ef0be1335e0bc828094770d0c51d4a678af2145c5334cd5948a1b0a65fccbf0f4d334e17e863a87ff0ffc20585ee99a315a45344ccf826a128a666c48b0d49332e0f8836492b7186c4ad84d0999315bc2674cc782fa14f40e54cc58b0618e2661c46d0c71153622a854d0cad307e60f842699831cfc2134a798af229e265fc9e5197b11a431c4cbb811a02240c58193108a0b442a081c8860309641804cb98726136265bc11117c132d6268861504e532ce126860a99630ca41754caf8ad2154a656cb09117d32ae3458364995307842b14c7784fe09ec0858c76864f09ec192c325064e0172652c27f04f6136c26f810b07ee31de103805c98e7145c30d445988c6121c22c49fd841a27f2634c6390c7a15fc183869498930fe4087805c81ff03fc0754729890e2b1c22187a70f5e2bb457487230eba0e6c22b865b1772128408b82190e512f0e332824d0c25126e24d863d00a7125c249805289371ef43e18a110d16187c24d836696db19645048111041e249a5a8c019002e134a3e9c7d304be19e25a7c04b0f06161a52bc347125e0a3c2da8a568f2f21040068796965f095414d828e964708f4313400b801631222d3c00b0b4d2c7e0058c68953f002c5a84a0d80162832543c00b16d920f6005883c94ff002c54f4073801601ca038c00b00e100be005802e80eb002c03a4031801600c2019c00b0065287e0058a1e8f77002c3dd45a180161682524c00b165d26ce0058b1e92cb002c5244949801626ca348c00b12c90176005805c8b5f002c4a4459980161662184c0a902760c240658bc30d2200e22a7ca4f0c350fa61f483ce86df29fc38e42df854e29fa083c00b1646003c03880730b5e1d541ad810705be078c1b78bd10ac1078e0fd81e285bf0cc416f827a86df2dc43ce410785be0cc413d800b05be2c8c19880730e9e0dbc102827d0a9e1e140be85a704a2041c1be45af85be2c8c007833104fa002c03885af0ca20434543833b192d2a1e0758a008b5f0dbc54385b90f390b7e00582df1646003c198807306da16bc3aa8c7305d619441b78b4e98e7002c500807118a116be00580310066329216fc00b16460cc403982df0b5e0b0c12882010c9516be00582df16460cc4039874f14a2192c1b7820107f2094402e85af021a05f414142df86621934005833105be1d3c6398b511646192c2d383f90b5e081413d42df86620b1c16f879e98e70cc46308387058e1e7c52882df85be192a630c33102121932591c3310cca2c8c2d2864a96471994198864d00162c8c161874f0cca0cc43258a490b3a04340c1828098a304140754b238e9e1994198864b001631cc52445ab85420954591861c8b370ffc628454f801e12fc2d5879d0b7219641a383410eaa1e8c1918a8685bf002c32383f906de1e743a7854f0b4e292402e8785001e081425685170b7209ec14c861d0f4e0ddc4b18659150e1d5416f89668a9f191c22f836f0f3a041408687ab0ea2318413e8443090e1d5414c861f0f4e)))) (q (q (ReplayFast.packedGroup 6 0x23c04687e70cca184a11ac8510646008442e806f00da179c11a82790bc2054a13cc02110ba014455142358bce01fc0d5823300422174036806f10c2178c11a886504f22fba11ac5bb0a3a12cc4fd407f80de01b4035823310920adc0d5885100422174402807f0f96142429a852310d2218440487a70f5a0ddc57589570bc62e842dd884d0e9e21c419180511546194442a88650ace2a4422184b3153620c463187910aa608d42458671047629c2338c9a700de01b403582331092201403f87cb015611d43388bd90716063a3a7c04d145e159c432856103c21d3a338c9a7086d08ce566886d0ce208cc3388299004221740468089198d2b363388299158b008459f885c8ce3008442e8cf910a21f3c338802110ba148c29a806b00da01bc43088690b762b0657688588ce321b4338808f01120f0421e83ba8ce319c41c988550c3e1e9c4d3867100da01ac0378a9510b119c6010885d0ce221b442a844510820b3459f4a918ace09e457b85f0936705e44d94a85861a0a6c5664a7b813610ea517c56b0099280e2438463094102be137827704b602ba4e2c9fd19dd09e6010885d0ace164c13c47e7804221742b3859d04f3013443840d5889a0f02026c04d01aa008442e827910da1f3e1638b3e8e0f14cc4bd4279938a0352119c2ab1089013642a87e714061ef4508804d176e21b2026c02110ba035442a84730fce280c3de87470f821d743e1868b009a05e43a7404d8e0e21144288855100a01fc3e58a2f05ea013413f82cd1082111409d87cf086a10cc25484a306ce08cc11c80a707b625142cd404d804221740268279029a02ca517c04d143309ec14082cd01651f9e06a885508e618e414c88510042217404680890f7a28443f3886d057a21140be81cb0a1229923f3c8510e0e0a8c42240d581aa286414c806f00da01ac424829f0fce210250cc06f00da01ac42482a110d9280e0d7885481ab035442a84731509035642a8473140601bc036806b109221542398a8d0bd22864436806f00da01ac424808b01122104227825519ca0b4c428830d04e2026c06a80b7160d286642a8925888611cc49249c590aa110c239802110ba023404486390f7a284430f861b05320aac2848ac51089266e054829f04e1200e17e880292e70b34505494b853e2aea3f3c44f19c91c1e010885d0a760234044817d14f51b66181863a8d9b05f4161827a8d6b0d04597468983e607bc0d9461183162712278c1590305134e194865084db1a3c01b81b68487327418d420d83c215820a3c9a7086503761b3836b041a090a050c2550525013e2588147099d011628b84ad19a10086036806b00de184443680dd1092134c3d38a230042013c42082ad04aa1ad4010861110da145c434850d10c21424047808914720eb42e880a1077d0086278886100de01b403580dd109209b4422861110da1a2442082b9008a21c4010861515e231e2010c7cb00fe1844436806f00da01ac06e88490d12210415c84d30f4e2794022887118b22d2c510826d108a1f9c34c894f02d6288c402827312ce027401040458c2221b4037806d00d60374424826d108a05ac34488410572134c3d38a230d6a33e4428861110da01bc036806b01ba21241368045109a0c8c422868910820ae430a86d918f113c6037806d00d60374424826d008a213442284d30f4e288467c88511592159c278887100a20c8c32844f189a61e9c510806f00da01ac06e884904da2114564816b0c2221b45f483e309561a2442084490f5e1d743d6895713ca201403f87cb16963164399894f12ce1a54025825b12821d041c484f10b9625cc5ca426d8d9a134c3d3806f00da01ac06e884904ae2d7c308886d09a61e9436687070d1221043d38a2300de01b403580dd10920ae41368b4304ae06ac49b870d100a01fc1a3875f125e0a445a98487168e249c35286c50dbe039c5f5470789121d7a366c84d0d9a1224516865710c216d42e088690a5628e2366c61110da01bc036806b01ba2124344884109a61e9c4f286cd10e231645a587a5126e01fc3e5894b0b0625143834973826a122c5f0496d8b9a196410a8d008e0f0ae4402807f0e0d252e5a582b9100a01fc3e5863908ee2514383c255190e3212366c1ab00de01b403580dd10921844436868910820ae426987a5126e1e9c5118cf910a2023404583230d9a1c1c1c1866510d2252c05488549297134c3d2893700de01b403580dd10920954308886d0d12210415c8c8708921ebc50d87ad15d61e9c5118cf9100a01fc3e5827304e205b436c8791129617c42fc8b4714e21a9407a86931945252e402807f13362cb23c8c4230b82318a383c05119f221441b6864c8d9b01bc036806b10920c8c12a808d011602241be833b051e062c0e0815f0d6b2aec42a468999f22144037806d00d60374424868904aa215406184d30f5e1d743d289370f4e288c308886d100a01fc3e582a1168a1c1c167884502d609cc05580a312ce2f1435a86cd017a04f46278a2f124d1c1e308886d00de01b403580dd10920a8467c885104aa134c3d289370f4e288c046808b01121c1c0af816b108a07040c5828f05260cec05b837d0f22034a383c255011a022c04485ab04e60bd404d837d15ae034a344c61110da19c6221885489a701bc036806b01ba2124308886d17c6210457c804f81ba) (q (ReplayFast.packedGroup 6 0x7c42f746d793021f620b7c6d702dd25664ac861c9a53196c1a388bf1536230268dc8d91a36238a693c55f044e158a692c92f1175348e32b8d1f0b7634863af88c09a3f1d7c45e4d1d8e66234268dc8df0e66236a68cc485185b30b46274d17868222d2428c25510a13456443844511c1344e1a388c4990b231419f88d4966705ac4594b1d96660e0a363c8c5121a227c46a82ab067a1b1a586cc850c7a2c3458e4d119a2216ec2dc88fa9a2323f42e289029a1f0b1c13e4d0d854222a25c8c2ab172133de67b88dc99f321544974cf7985e236a087c10d021e0a02679c8b70ce22292363c8c512022434363889e990b22ec4fc88ca86b732141ad4cef864a0a02675c02f087d32ae47b8cab12193396156887e82e30e8402e415182a205c2172c25705c932b645e8cad111933460d6828099971aac3e84cc9919e30bc4664845908a228242ac8551155331e48385c5120132ee488829b11a5183e332860e983723e44838c1b121532be40c863a995723fc399890899532b1c4714ca39032328c47c4ca5845207740ae4ca3920e15a44854c9d963e1872096c12d087d321611682250ac11e4e44e8793118531e65d088c4944b289430d4c77896613ca634c99f1215315e23988d898a7314432c4b7b96f62412628c8f30b8a23c208dc2550235313e47e893312052c4658888f3096623c2624c903113623d448488af095a184a61dc907008a23e260ec27b05020b240594c11986222425f7c25517212fae495863908e6231a5cecc570d4e0d345ce4be98b0607dc3134be7920211a447349938a1a34044c9861c97cb093429581c8865b01740d6832c97c305cc4304b9587d632a2172c3030db21b441724b8d849207025c0c30d06cd2db628385d50bae003236bc6d70d312d4e65587c2952f147444b41ff83fe0942369c3a9087d0dfe1fc86630da60e0c1bf810905a601740fe8b3305dd1b4e1fc820116ae0172270c5c909c10cb6058827c86570ca4269827d01622592105c46908b506b6197832d00b905c6186820b06ca09bc0f681ad03321b4c0b84055861a1c743de805506ce24ac53e81f116da03dc54b41db8656076a58fc2ad054e21e2583c7a713ca27d45838b1f165b17046204b1f8696304461d86a118d12c1e4fa87a713ca304432d8a09091e1a844938ceb18d12be60bb833705012bde178812901d50c7e190831f00b92bc61e286268f0f1964504878695cf07dc6654adf8546097c0c6892295af2b5c44a851511e12b5e286851b112d2b4647c851b113d00860108c48864f00841934acd804232922d3c0210b4d2b160108b1e953f008454f4a8780422a1a41ec021107929fe0108a7e801b008400647bb80421eea2d0c0210b4129260108a4892cb00844b2494980422522348c0210d2100f6010803c80bb008402e45af804216ba2ccc0210b312a9e0fb8c9095230bc4175812918a129c6286816d12d207dc1374a57895614342664a4784fe05cc0174a33895a33220c3c203030d28be0108be4945700840be8c5f09be0fdc63b4a0d868223424fdc61505250c960108324881302c4162827c86bf00845f3412b825e04aa08dc29d0326143c255816b09a21d943b7896b126e1ba437f8d0109ee0a3c14984bd036609bc1398409023607bc1af80f90d4228aa4d5c22b0345261628b8aa692f300842ce8b31141918ce16886670c6524f620a83ce924314c44bc47298a1a2bb423085bb0e5121c628f85008f97143445546db8a861f2a369c6db0da518de187823d06c9046622d8455023218da436c4ad12410a5e1a3825d052d21a65d088a090cb1ccc4574861833a071a42ec3470cbd21562e288ac880b1c3c32d865708aa0864202878690a30974450484d98d618e2422c8bb02d62232420c8c10af222ea402c2a51309002e010800a881b10341f3842e8fcf008400687a087470ef41df83ef07451f4e01d81ca8f9700ec0e447c58456014601080508f47097452b45b78a2616da3c9c1ab1741177e2b98ade8bbb0084080805c8907177403d85de88ff11fc02c84828f2318543e9474f802e291a379c01712791b3e28a89fa8ce309945d0418f8052063a309c2b718f1166e04186ce881f1fc45c64279895a32ba11ac519183908ce28787c483c7021c2cd408d8056314a045c15903c501fe1de840f078101be010800d0f2501b6010800d0f4501ae0108a3280a30034018402199f20082026c6c10e990086037806d00d608cc424804d00420a7c4204021809a0a64010885d00fe0534436404d80de01b403582331092008442e807f10da215429c8851011a0b4c4208255088a02a40288871009a11cc2b384db09b2057c1c989ab1575014603f886d10a2022c028866304f2023e191864c811b01fc562886c8117008442e807f10da2144044c2d1167d01fe42a806f00da01ac11988490542214403f884500de01b4035808908c22162044c02110ba14f4221806f00da01ac1198849011a022430f87a70f4a269c49b808b02be072c26f82cf07262c0c420408b944601bc036806b0466212412a808d0116184c139826f1082026c17a82cf0de62b5c1be407f80fe023c11a88708c27269c037806d00d608cc5468848846b01342b3885508e6110c010885d09b20e4c573806f00da01ac1198b811091023e03f81ab10a2023c434823504f321341198ba0811f) (ReplayFast.packedGroup 6 0x38361c9843a9c171124221887a9c03230445d88c51a56299a61fc15b0345138e3e98157035107ee0be84e283cb07ec0f2456d847a15b42f8423b8ada08ec2f848219042242470088f49043208461f889c9c13110c45b41c78076071a6c7c23f1b1d381e56b861c9c0b14a42814e03908e308c4214e018a36226a488cc95122222c26ffc2a1055a21d252ec2cf14b926c64d8861c87c304d417b43db87c20f6c2504dfd920e12b447c4dfb915e145c4544c178d42305a555c421155537e61648a2a9bef2c7c30f4c3b9216145c47c4b819876242a57dc13f15f529e648288f70ade243209cc13906cd1c6628c8a7885230a4438c8b809beb0b346004df394e600326f8c34111a9089e11182270a01178611685e09bdf00c4019850493e7198c4f94ded8cc6023a6f5c255115137a628284ff045617826f3c8df0b7223723e2c5050f8a13fa20ac419082a13fa6f0cde11111379625985549bc722ec45e88c10e6623124cdc2551335378644088850e6621fa10ec21d1199377e08883669b5b36b446d47f58fea20bc43186269bbb1fb4413885b0c4d2cde1688667166d0dfe331837f011d15062a08a0a844b0894178442f88e610ba5b9c56f115910be3f98a7c87df09545b943bd877e0ef41f7842e96332c644604ddb85222c1468b4a0b85aa282a6dcc4451b710c2622283089b6f36dc457462585361892101c2030311376622585450c512ff65fe863c9baf30dc546472186822d144eb89271b0e25143e1813906221c8200ec7470d5210cc130825f0039375602c80570b61374e0bc8d969ba3015c0bf86909b9f167c5984dcd859a0c9e192832704fa05fc058805c93ff14e44ff4dcb8d1e1a5401b8167037135f612a86a896470b543f5436388ea04de09b84a2846f1d6c3c785f7046e0d8c2458489124e35f459143638f1e1d6c253865d06c617da6dcc7470d7a17a41844865915622a443288b29a3b11442a28db8955f196c32b833b0b6a29fa10ecd1d1195071e0be8dc30396071c10e81a892a736bc32d424b934e2794557895281330b4c228809882f7092c0bd87d2949710b45254dbd815611d421a4bed815610d24b4c57d02da25a25b9c30d1b791a5e2e4869686ff0dfc59d49798a6a25e2204c32f0811191e5b98bec86130ac41844245810a09121bfc64706fd32ee286896c8323143c0c84301856e0c02630c37118c10cce332833297570f545d54c9584ca32ea090c3d5192903fe09080fe8043081c01047d3859e1f4a6e4c083010a0daa6e3c59309b5278e1a189e29b8b370c0be81cb038e09240d44dc382f22b326e0c8db11be36bc4cf4d279a4e022c2b14bbb82be2eea0a6c2d5029936fe38280549b7b0ac4054816182c201526ddc101016536e616a862e92a7254c13e47f3948a1fca3bdc50f0ef536de4548569115936d611481a89b6700340074d359a6a23026d8c157006136be1a388b69b5b171446e4dab853a22c258cc8fd11a22c6444d4da9820601726c2c3e11b0920b6259882c85070b0c0b982829b4f0b0c13e4d3b84ba259a145c4f705161a9a586cd3b120d260e5868d2b18ae34ec2b78cd30b66231a2dfc5bf0bd6260c49342898512259a6d2c44910e9368e111815b0351368649789a11169367e2cc86508f730cec3dc4b8d88922222129c19b1719070612981c09b3b0a844574d9b854218926ccc2ad1109365e0f0815c9b2b110c5334d93946a242a6c8c6650ca60e1c0a089648ef709542558b090ecb259c3b94225844a0bb22d2c77b0ec90cce2d283330ca509ae1358a2481ef021c04184a881bb03dc06e47ef84d610da341c3430fdd08ce11985850d0535fe2c18d7f0d071a0c0d74ba584661a0c5d24d8f806e06e26c6c44910f1362e041808506d1109e39e84269b13110c4294c7b8e7a31ea6c3c4890916249c4a28d0188f20c4431e4191832217346804d8587ca13326c1c193036d33b63d8868b0f4e27941888ced0c79130e4f28a210b06130c52b4d81805600a427b47018b9a1c02673c31519cd331623b8cc489e307ec27847ef99d21fba6bfc39b0b0613326becb99027212a25d5c40319290e3e5d5838f074e0f2c39b872e9af705ac5194d79857a0afc4394d77917a171445f4d659a2224bc6b24d7587fe101c3c78775134535ce15088a495fb073457e4d718606095c1714d6f855622326b6c65b0cae28342dd8d429ad7344432c432d858a0cb2604c3131811091635086ef048935a617682f1044a07925f7c901113e243446a88b3057a2fba6b3c2ab17dd359645f88bd154a22d26b1c193112135864568a7d119d33ae0198cea9abf27a430d4d5d858e09ea6adc34111453566452816b1121353e32d8d4f153628326abc34111a535564eb88ca9aa70a9c155888e9aa3196c32b8d430b8a353e4eb88ce9a9b24cc44c4d4b912e171444c4d498682233a6a3c41b083a141a0ecc1d902b916de12a85b696672ccc44f4d458b72242a6a1c341119934ce69988de9a830ddc2aa42f383c20bca629c8cb0682314a69fc8cb0ade233a69ec7ad12ae268a69dc47311b934e6221847314cd34de46d88c7154a23722f1c55f1a4e178a69ac733117534ce239890a986b2314480890b186a2352698c8db153a237a58cc193163134be2b585f09a5b230433888ae9a57231423988b6976b22f419f88cc93032ed446841f18bee))) (q (q (ReplayFast.packedGroup 6 0x110c46347178a7a37e237cc0270052028210cc6570432196a2d4c2c70ed513de03d835883fb0ca41788d6900ae016c0fe848109a50fe61fc866109ee0ca438b84d30b521d5413e86f901651d561fc85a90e2e134c330866309ee0ca416587550502286437ccdbb164e0bc40f086f88eab0ca42788cb105e214bc22d812900b22c9c1ac856500f60f3a2d4c7550e2e134c2d4859306520fe433084f71b760bc41768d690676056c4b88d6a8eab1f240bc86f88e2f0ca45488e1102b21be21fcc3290c9619341fc8239152207f402e8e11021a056465344f786520b3413e827b0162116c0ac84f68df301d4039807119d513de227807500e22fa222dc32915ee32c21c4cb4907790d7e3878a8a84730ca4325864d12fa169c2d48105021e05e46b4411d8af2048a083c3370c9501be28d8d7a80db11ec028c5750c710036139826f01f207dc64f400b958216d4006800b00de00cc028850680470f6c219400b99d628bc005835f020e01b415e85151832188c3d8868b0f4a24dc3d689570f4e269c00687170df2008c0c9834115be0a54491861504c2275c203865909ee04742e689270d3619d435c8389017a1eac2198c0504722e62083cac1020e003422d87a10ec61d541918ceb145e1c5c01185bb1b6619944be88590f561ca43c24107801a33ac517800b06be145460c845b0f42041c42482b70c421eb44ab8b090f391d8e005800d08b61e84083867110911d46155819316fd116e6758a2f1832002c1af85150c361e9400681930556116c49b8751183233ac517800b06be145430d87a7001a1eac0c987ad12ae13dc4d386f90046259c3c88389101a10ca3a8c7ab0df2008c30a84b7096a0a4c33c8091101a26da22dcc1919d628bc005835f0a2a186c3d6895708b6002c1af8ceb145e145400687170046064c1a6834f080e1a9222dc00d0e2e008c32c865b141217346664407945a172c20384f881ff145458440d38b262fca016c45b07b218e200dc2b300a9002e005800d00362f92005c00d00360034005802d0eaa26743c28ceb145e041c3b187e6805b00341a38c96801733ac517884905422124006875119d628bc60c861f0f4a24dc1ae800d005a008c005848713a2195c19d821904aa326c3af87551bd21e5c1678e170f420c8c17680ff01d604040694e17890e1ebc3ae87a713ca118c5a58def9772166c2514de999d628bc60c861f0f4e269c0068c670f5526b623089ac9b8b1d1c6334ceb801a00cc005844b092210fa0b0c341053609540b04c19888200345f4c49119d52f964eb806c959719945654763801a1c5c37c8023005a01443d5880d0886299c6d989d70cb62d14036834d17d22edc3a28299055601bc5f2876297d31e9c3d78a1113ca1d7459281af0c7a2ee45f446418596190256cc66d156d27a61538bb693570b2c4ec497b875a2afc17384131bd120764d585048e5b0cc42ce84308d630fd4087848089c72b64563442993d21872002c9e5134e1e6c31c843303ee03e41f186950cfe012c358872d0f06001405682690852138c4b34005800a0254640839e8853269c21983e317b210a44a04761800a024c10584570e4b100c1e645278c6a190416585268c83112c60c45b38a4e112c39245278a4e25ec68b86d30762149c4b9897b0c82213c40d87e110f2232c46388c9088a121c1d68b9b119e12b42d986570b921ef42e3801d168a1a92320c52712e6190457a887c8c83149c4b9881d0da60ec401e864115ea235a320c3410276111457a8a090cb2208c3f488e510ae365425487590ec2279434586390c820da42c1820f0e4136562108abe9a2f235457a88ee8a5f0bc417581290a5d33ee19d82eb17c130762da8da097c30d1c68b4b3191ca23bc2b788e8942f0d0446443b18762383c50b8179174e17ec4ee43b19662149c50b817909be0ec43144b31942e05e45d385fb02a5298e46a8469118d285e2938dee809b013406547b58c7218f41ec80f3154d1e7e46088bb0f6a22f22bdc57b19f51bee0b585190af23172232c667142d04de23281368da71d9c477846111c5138e63a84b90b0d10a64a782590b0e106e25d896682c30c340b0417182f605c2129c05d0b4e2cc206bc03b049a0b3c5f28db10fa500c6226800e805f0b3c01d84e30391003e01782cf0076297409f800f01ae00c467540d7801e00bc369400f885200bc01d82cf01ae026c0078b4908361044284853d0a8614c42a283b90726385a007c02f14ba04fc01d82cf006200cc01d82cf005e297409f800f006305cc129800c801f10a401d82cf0f5600c43d0892108e61bec29e85430a8a1e140078d950f3d1bee6e283a288531bec60e8106805f113437d8429183a00ba523c3f909011bee16780b102821bea214c0bf089a0b3c01d8a47005e05cc129800b07520ee421481ad04f5291e1678a63019a291a531ca630a7a0e4c2a28be10a86142422682cf0df6026c70bcd1b1956110c5124c1d82e60cc460e4a63817e1134167803b005e05cc6e18a63001a0ea41d14be1859e00ec2988be1005d0eee1d58429077501ae03d807704920724035837c927f0ae412d809d04e5204604a80f9127d077e186834114fa01540ef87c2854b0a9444345918b2220443054e1582fe136a62fcc5f108d1e76006879c9c27223c1608878993315fc64c4e11821e2862707c51f09fd) (ReplayFast.packedGroup 6 0x2c8c0ef888c97e7199c55b4bd7916e118445c4b8597ae179c5c288b897cb253430a894697af23045ddc8b9090e1afc4144b85917a28dc4604b5395ea22d2276c61509da0a4a5a3c40b041e1a823b0c45708aa1d84072806707992cf623e8683814e26da036cce900da1a5434184e10cb12c662618cbb0c4d2b062e18aa986861962531c48b0222128a526c48b199d00164d380050d850e5e12d80a304e505965e284cf099a05941cb46d18db21b446b8404d809a10d2300c29b0c010a4612a8290930718d44c14811802a20424b4ce091c01138e23984e286c711141b146418a1625a22d9c6410b65292644984691121282e1d489cf889a10fa4c4cac512ed24b648e861d0a2a226a401c9d711a918a65fb8ac08b2b164c081858b011219b46ec43ef9ab60fba1b9c8a70ce222e20aec00f1109040e2b385950b26040c29c844b167e0e74314836d02ba0dcc3e1c64f00e10fbe5ea86588377260432c41038b16164c2ca856702060e4c1f781bb1be2356c6a185bb142e0d04463881b0fc2223c5318cbd0a260d3412a8193053a195c4268aef0f7a12dc25a81e30e8e1c1433a8439012202820ddc58b0b2616542b381bb0f850fbe3fc883310ce242c00788af110a283446883ef11bd040e2c585930b2a2b142b387c30a722e1426f815903760cec0818cfa8f8734b461a8be119e61f0c4968be68c57235409d88888b2b200c3158595064a01c40f081790c9e329409448038c5616546e682c7136601c2315c5930b16159c3e785390cda2aa4401862a92c3121c43e4803858e2f8461a87c31006370423488eb153a22e2401cbe711b51f0e31c86590f7a1f0c4c087050d162c642dd88bd1006225a0ffc38703fe0e02496c5bb1b4121b6018884282bb31e45d08cf302ba34ac45081af088a02a43de87470bd210ec5dd894a8fd7245c51a87a7091227944fa8ade8fb7370c038472b922e14443d68aeb0fb51bee1a088c6821304241c1465d84aa22bc373809b1212237c32e87a7134e10f423088ea8cbb242446f844304aa22bc198827b158e187c32e817d0556226a32ec90911ea146c44d80310fcd10f62218434876b146c436421f869a2d1c32e41ff843e07fa007c8eb087a2cf421e82d3001e2cfc47a400f887a198c4858463001e0ed447e825506ba20cc25586fb11360a740b5841f0626259c0d9c50f03261b8c38187730366326c0c8840704891bee21e82d313b118c60c9829d0a1e309a007c43d05a61144457800f076a23f43f5876b1216121c3af8d35081218c4278831d05e22124075464582ae0692318cc551a4118066df8b2e80ef01dc09443d1854609541e84483890e23aa21ec3b511d6121c6b643d182d60f4220fca4d04dd0f4602a830d0c010ed660082d3141a0ece29689ce86ab00f420942298452069a0efc25503bb0abc0ef41d9855e24b418686fb0f7907160388961087a007a0dfc21d11a906ee0388d6b0cb207842da83ed09ee29220aec8750ce221da0adc8c7151a21e2095c255135903a64758487189d01f603e8af10c6214ec6ec89d9037603a41aa82291b6a056c4c4812881d301f44ec81bb1bb214ec038815b01d21cac26d407d80fa04aa074caf10c6214ec0ba8dc701d104b661b8c6682572bc456186310a76282c4ec844b01d2164c6e384d9037e349c1d0893d00f103a65618d6480fb2b0c57886310a7601c40ba815d03b2371c26f84db00fa07746ec844b04a60e8432281c507a20ecc1da848301d2002c68c841e81d303a4095812d05d92bc61d6896100e10f1e1e38af080af016c02b848106651f260b589ac8e732f5c454445b86521f24178810108b5100e20181d50dda1ce4034848f17552afe17a8b530f352a1e29a8dce86eb18341ba8608948f22642b788948d63164c35882b4903b207427f43e189460f84250464d8c9a291c325495d86722f921dec66306622a1c4ae8a9e87130b4c08940c194fe01c203cc389077a10fc03c80c08827112c29c8abf075a054c20983bc882b349c20a83e8955314ec55446b18d621942318c6630c612dde2c58b7684a30e041c3821f04a125760868d0e81a725741fa80d285e70fa420c85608207040c17944fd9b6213f426d4ac9895612c40cc44f780f213da4eac29d13a90e5e33a83971289275612a8ac913aa25324bbc5610832158a330c5d912ed0fb62b0856507da0f3a23fc47f07f2276c33088a70d832bd4451466188be11fc4ed8dd90cc22fcc68e86c10cae35b42da82e68d83121c46488eb10fa111415880a9182e239c546813b0e9a269c3608759019612a401a8d94982f121c2dd8c05942e19625f9c8d713b60d6657a88c682530bc4175812906b12fa61f5893c97cb2c9c3254af784aa375a4a5c25512952b7e2458c169583364c4804a9199aa32f22e6c1e105e10d262e683490cb128be61c8122943312d44b349df910a111c46f49719c1634523d5c7ab11c9156e1f6893d0ab5248e24388e490b32d443f6484986a60baa406c35300151f9e3ce861f18e636623cec8150f391eae28b88ea8f430cc46d3479d99ca187a0e1c66313bd01d62dc8908808b2394474804511d501ce295824d038501c6038807500e6002a2adc55b09fd1e5e2eb85d500151e460c98b2087570eac41c478591b2145c46f41f983f209423b1c4871a9d15363d387230a991aee2ce86ba8eab)) (q (ReplayFast.packedGroup 6 0x213c38a88670a32021404182d307f2212c308833f06d118461ea808501021c7438f86e515d61842169c3d50e3221ac0e1884f0e2a219c28c84bf035602140438e0313ee1b9438f878f1b9217e461282f50ace16d432884ff17d2157a0e1c11303860a64169885310ae211c41f82550f911c66155871510ce14641ea8085010218743d68aeb13ee18466128611036d1c561ea81ab158621ac28d83e70cca213c304c2bd010a020c30e87b10d160d041b443e78ba216342b0855f0c1618242c8821b07ce093c313c94915950f561ea852d055621aa1eac3d50a5a21aa1eac6270f5a27dc1ea46278082010c02f806100c600fc2918c4b1bb90f56020804300be0184031803f0a46377428481ab1c062f040af86270e3214a4433828105ea02140438715109e0cc41ea886e8e331864140827f05ea14a44338715109e0b144b847159236283c6e44627813614245e085230082010c02f806100c600fc6ee8d890c421e9c4d388530c4e132c21b46278a12021404385290496219a120c9fd048116de3e684a28afb20dc3fe892889070b4458d446f84ca294c14f8872887b279431a86d315a90f562bc824a877b11bc214439d823210e2179c2fd085109a6134843c84c7335c038424b8c3607164c685f8832312c413186a682bb05ac28e82b702ba15f40f78c751b95057634e86990e2a1a4c6c78318826f15d43b84103820600f43368ab7038a35b2081c2c7007a2eec284852d0206346c36981c505e61524314839d10661fe4433889b11ea057447588fd046611142558d7f04961d643b98a4d026e06444f78626873b0e7451a88f0873b1ccc2bc889711ce1fc442f882b0c7228bc3db870f022f115c2bc86390f7a1d1c32b865b0432170408b89270e6e0e741ea839907990e7638c843901262f12179c03d177614b40818c2d038b248c241848717ee1ccc47341038662198c1de895d0c9900f64ff87cf02060e7401e897b05ae040c17981c512010bce16b86d302060e745b98b3f05321b541798aed114d0bce5b986190cae19644b08b93023e0d3412a848301522ff418a8313088a121c143882311d2239c17b856b0a262bba0e2c89f121622cc2db8906820727fc3e7810313fe2c3c0e241038a72040c17949ff85ae10624bdc53912f510663368b8285e70bcc26d42d78a7210645d88c1f05ae27fc00742d785ae2cfa60fcdc70b260bce3e384d905e6158a5d8c6631705106629c83f901162dcc49780788117371c2c98d2709b20fa41d0807b011615842b18419079d0e761ce8bb0980b2a8403c4bb182862dcc60249ff96e627fc3318143180927fe0a189ff17620b4c60cca171865050e5b98aec824b04946308142970f15ac0914b739a222dcc5c34bbb858e26925c2c8eb0b7223a25b9c52d1a211e7e3d68957125e1e7a1e8c8cd1056217c3f88d4307a1148629084d8966317442b04a6d8732134213cc5b904f1201e1a1880694ab099c35084e1188124d669e86208afb15f449a41279216049c4834a53853a0aa443a4a4790fa02a446b441b8f7a2d1434b438f8c6a0e3c20d49a3890e3542002c469000920661d483be8ab3294c1c78d3f0ab228ec3d389e5184e27bc6828d01170915665dd8443071e246469f44a7868a377a1c7c635071e29e435f8818871f294c5238b11094e1434479882710b631444d187a70f5a1ebc1bb89570eba27bc4998c2f090e122c52a8a6d102a2cc410a821114260e3c2ac4b31984e20642f38b850d4211e463d4a5594a6129c28688f313461e94499848b13de24dc3d389e5148e2b5c613803116e634346f58b4b19062d324d1ca4714a6129c2868ad713462edc5dd44a7894e2b1c5dd44a794a6291c58887a70f5a1ebc50889570eba360425388f310620a2461744a794a627bc4f28a55184e20642f3856f0b0a218c61b84a702222c6423c80f50c79129e65d89ef094e122c58c86a108f21cf465044a7964a307c25349a38f3a00c468647718aee24cc61787711345294e60c8a478c6a291c53c881914a6199c20dc41b1a7d294e31a8a47156e29e2523c635148e30dc69f891914a62cc2523c635166230dc61a86351032294c30f8a47055a035c5364a53890e118c3d78a110eba2c945dc8a52986f110c5dd4c358a522062529cc27168a294a613c5830aea23ca529c219170917963058a530bc93066478856f11f50136054804c88372bd4598417384be106a039c17300e5247e48f8070982f1e5c3064b85969a23cc2c287f4969b15dc2b78ddc948f2e145a68a46977723742b788d8970b227c5a6cb85169a328c155809914f12e165c2889f054623525c2ca47170a0a8c4654b85948e15bc15188ce96e72dcc4544b4d969a227c1548888969b291c1548a6d910615bc43f4a2d8f7a284430f8a6c8c0728b42e5860296470c4c5a6863a889f279467344138c36279c67343898542095464d401b8682006a133c48f1a0507662558a2113ca259c50382670c7506f603c88c3054e22d403c88c305420ab46b788a1006221da03ccb850a5a06f200fc44b075a01e401e82d1003d071659f841305a200f20dec9a5038a2eec5c2844b075a01e401e81bd124107165c281c51bea22820e2c1c5118a0e245c28be1076507165dd88c1089e22ec59188b503b2223416a81c517092c8e5878b84889f2e14587844f17ae22d43ee884b102e) (ReplayFast.packedGroup 6 0x219c289808501020a646c141898302219c02f80610082018c01f804300de103c2898085010e1e3c3ff418183021afc42741818546061402f80610082018c01f804300de103c04280810e3a1b940c0850f10b606240af81930361062602f80610082018c01f804300de103c5bb8aa50fe90606372805f00c20104031803f008601bc20780850102360a086c6d314f901be0c0810d10d601bc0af80410086017c0308063007e377428d82ab08a1043608680410086017c0308063007e06046ee806f02be1fd40c481c30a32219c561886f169a2774561886f0cce149c4278253108d070e02080630086018401f805f0fea02140438bc10dc61b94510878f146621bc561886716e615a42f9418985323004154883e83030eb40d5806f0302148c28288390bae2d920c0c1ab030200f4435418190ce148c15581c280df0104031804300c200fc02f810d0fea060442381c510d6092c437806f0312216a037c2b702d6146c0378a3d1781062602080630086018401f805f021a1fd40e2886b0302211c15b824b10de06244338ba70ace24944294189810a021c28e856b0311092e0c08847038a21ac15b804100c6010c030803f00be04343fa827f0a120aec4338523049509fe13f886705770adc02080630086018401f805f179637740b5851b08a109fe15b804100c6010c030803f00be04343fa851d0386092e031806100be010c01f80411bba308c51e8c30838b07144378ac310ce04340c088470082018c0218061007e017c3fa824b0f1e1da4618885b158606ac01e41c5821a0604423804100c6010c030803f00be1fd40e28253109e2fcc086804100c6010c030803f00be1fd4042808710ce2dcc2fa878d13ca2e1c42b4253861a0abc3f18dc8838b018c030805f008600fc2b38c0716990606086818110d6071413f828105320b1c16682f5109e20fc6e482d30e3e21bc57585270496219a0e2c18110d6071441f825308820b4c15d82c715e50aee086886f0a4e219c12587950d16213c15d818485a70604435810d15860fe416988671096213c12582bb0f2a1a2c19e8d8a85a70cc46ae4253830221ac08682530496219c561852710dd092e02080630086018401f805f0fea179c5b9824a84a7071441f809b0102020c3c786bd0552032a125c085010e17d461285670ad2142426d885a838b06046fa886a83030104021805f00c2018c01f824b1bba146c086825310de06046c487f50d1a07143d882f50d1609ec04d829905a60ce2125c25310de060404d8d890082018c0218061007e017c08687f50102020c1258acd0532187c0e187af10ce286c34880cb016220fa125c085010e142428f88670ad6092a169c08101060a64162861f143a20fa129c2d30302026c6c4804100c6010c030803f00be020404182531bba1a343d787b114361a2c065883f066e09ec1628339830a213a19bc2f50662372442742d385320af413d8331109d094e04d80810106187c3d78a1b019620fc05885a70407148c26d41819b12080c41f82c1030221bc6468281109e0bd419b83391b921c745088c4b0c46216c28482528303080c41f82c11b12043430f87a713ca0104031804300c200fc02f87f505020bd43be8b410ace06041c742039b12080c42782bd05a6187a101c2c504fd0716521861a83032e9c433410d821a21bc1ea8181038a080c5dd886b1b12186c3d7875d01ee089e23188568407089c101886a844f14741aa41c587aa213c0e2886b057a089c42d81c306ab31fc43342d38f621a2c0c241c3810a021c28e81c31012057c3d684db15d616b2113c84f038a21ac28d8608838b04340c0886f010a018c030805f008600fc04380410a4e219c10181c51bba15e42fc878d13ca047442b41c5821a21bc0c081ab0a4e0712101c10d10de060429388670356146442d81c59bea0d520c2c3411b150606086886f010a018c030805f008600fc0438041030a219c0c08ddd0af214642fc8847030a219c020804300be0184031803f0302377428c878f0dca0a746114189838a20220c0c189030a219c0c0810d10de0f5404280870406136c2da856710ae17d43c689e50245080e0c083d509b6156c2b2418987aa080c0c48500840706041ea855c83130f5411381ab187d06160c283d5035631141138c3e830b0f542e8895f0ab615820c0c8470356018c030805f008600fc020815f0f8e06046ee81850312080c0ab820505a62cc443342d3821a21bc1ea8085010e15e428c82d310d614041ab85b50bb617cc675878f0f1a30a421e884f1092212a0c0c15f021a21bc423808501060604427830d055e0dac38e85e9150910562c58b30830306ac3e383d5082a06045fc88668303211c0d587c7082a057c086886f07aa021404382d310d614840c085670a020d5c2da85db19d617d43c689e5087a18ec42582f51091105626b85610ac617641f442d3856e070e28e8415101104361ea81c310b6371c2c98b7d02be13641c9810d109e198c332886b10ce14741698847056e114630e8415930e2f02169c3311546117c429844315d104360e1885b07aa164c26c835d05a6022c19484d307ea1204086826285a706ac1ea81c310b60b4c5be85931b8e1f1c2b085d10cdd0b4e60f859309b2371c1fc841483870f5438c886b0386213c1698299057618bc228883e85a70f5438c886b0386))))) (q (q (q (ReplayFast.packedGroup 6 0x1de4384802b008226f414c86f882ff00ac0208dd9102636043bc880f008200ac3a5880b0e121ba40148025004e0aa41498295036a09740af8079166a0d0440d410d805601045c1402b906e00ac419810d05420a9c15582ad1026206c4078031101500ae0bf880b055a00aa0bfc02b05420a9c1558813103600c4407402b8056203c0c48180805700ac0148b21104e009c0e1829501420d040bf881283871c243d881c28313110c40f41818a2a01040148025005618843d689f712ae06dc1298a13148213e41188833105e209c2da858b177905fe157881a808300a40138041106e089c409828302fe09fc413825303021de438482ab101e26740c4427f82fe0a6c0208837005200ac52089570f5a2af440f417f8536010441b8029005605fc4138a4112ae1eb4563881e82ff010441b828310660a6c113881300520094157880f057609fc0af817f05220e8419687db12e20a644ba42918536010441b802b17f220bc40f84b30b8a110c4ca427f8506089c409829104fd0aee29a883284ff089c409829b04f60a6413f42af8586266429b817d05210a6e14182271026010441b85090a2214542868833101e209c0be82c313320a460d6859f09b90a0e1138813008220dc014802b10360a0c41d82a71642209c14885110a2a20cc35d880e8523206c0208837054e09fa141c0410c6a19aa13fc041106e00a4013861d0f5a1e944ab893713f63602113c041106e0a841134253805200ac28887de844f089c3d289370df1089e020883703872edc40f4181808220dc086c029005614442dd8b5d12390106014810d104e060402088330e6628fc41d87790cc61c2435a881a8083060408688271586199c40d883b005200ac0208a410ef21c2435a4041804e143c4078d1d101604ec1a080408303043441380290056204c12985c5105e0604520850f1356203a0c0c029004e1de4384818103130a5c40b418180e2070c557410d83120604113810d0cce20cc2dd82538cae070e2438822821b204c40784e5005200ac40d82af038620cc299810d142620bc2ca8bf916ee1f1c2b085630ba60fa2086c813103620ec3b989e50219070e0148025005616ec28981c2844f06244098181101e00a4012802b1586198c419881b0b76144c15781c389f21b84556418990462cfc163818595ea206a0c0c1811356204a0c0c07d1076207c41184690302022440d418180fa20ec0138b0a819700cc23181230c7a115422b81f707b203cc5a74087904e0094318880e810b148c1d685051b62137a040c38b0e4e1cdc1cf856f079901be45b88c50f3622e2031c50909b2243a02fc58d1586199403188b10c962524332858d158610b44bc88f700be22742a18bc280bf05ac02f8ac30646230c12b82f50d4e1bdc14e826e80c70cc432540618a8632ca02fc665158629d425584ad11fe2414294858d19660f9a026c8eb158623b2021c47b16c100fe019801317b600e2019c03310d601bc421803f05320b2c16a8847107e013442b404185360a4201fc06f108600cc4ec886a8067020403788430082010c02f806100c600fc0428ddd006614340654033810201bc421818b03020104021805f00c2018c01f861d0f5a255c01987f51062032a019c1810c3a1e9449b8081031606140c4884f0082010c02f806100c600fc0428ddd030202040c58033081e264c2da8da3010e219c30e87a5126e01bc42181c3067636d4147883d04aa0c8442382f102020a0a0e2c3231595070e020804300be0184031803f010a37740c08081031600cc20789930b6a06244278da303860c842d741c3810200cc6d182ea83130604040818b0066368c30e87b10d161e9449b8b171b9207143dc884a8067021c0198866830b2dfc425403380de210c2958b9b010206740194087830218743d68957030a021c42f41858082010c02f806100c600fc0428ddd05fe0202042c08510ce017c030804100c600fc02180870312103a043c06f1086021c04040f78b6a054a065c85f010f06740384085810e213c0c080850e3a28445db8852810f021c33280ca810f021c065c86f10a60604221847301ee2eda043c06f1086020e29b859d1786020c1f886488107252432540818102217c037892110850206040806f1086020c2a1884f0302021438e870514221874286885b00de210c1a08aa50cb2218c274858b165e317a042c1810309020e4338511109e0d040e240818302021404381c3030201bc42180810106021c125883f044e21bc33288530892187c3d78a1b0eba032c25480a908be29444234227830209fc3d7875d0106021c12982270951092e126824a84ff094c30f41c583020712129c06f10860934224883f04970b3c36d4189830202140438188838b29945078d8a8387219c0c4c5bb0a22263c48e418185420ab41538847107e213c436806f830221ac155805f00c20104031803f008601bc207818110d61454343805f00c20104031803f008601bc20780850102060443585151b0503de3d7875d01ed0136040808310a61184222804c830306044378ac30356062401e885a8363121c616418980be01840208063007e010c037840f030221bc56188670b76144c612878f0eea2ae20c0c1890dca06c40c0886700be01840208063007e010c037840f0e662cfc42d41b180be01840208063007e010c037840f0302) (q (ReplayFast.packedGroup 6 0x2c1a08dc033004a046a19ec033154d0ce601280330809090e0198242866f00cc0128728865f0094019874e85ff009401986f283c700940f1408d8066023217bc03317310ba60128bc485ab0094019838c85a700cc0128b74859b009401989b8858f00942cd42bb804a00cc1ca42a9804a0bda14dc0250c8d0a0e012803316d50946012867a845f009433a4221804a19e2100c025128107fe0128033124d077601280330d49074e01980250d41064601280330d01063e01280330d3501a6012803300d105de019867e825f00cc34e404b8066012a083c0330d3103ae019894481d300cc34a40d18066063a067c033004a1a5a066c0250066074a058c03312a9021e0198025115237ac3f688cb112a077447c40859156225c1e8890080df0c74424405986523194326404584ba230a014c1790d61009e576892f117100260138031008a016417a81ad063a0f4c03784bf074202140048059035a00c40138045063a01bc54380450062009c02c81ad063a01bc1d080851226110c014851d00b7145447e4009804a1b4c30e84290f4e23bc40088e3118a24040c4844304ba28644b38ae900b612dc048800880df0bd40618087019a18743d389e5016201ba066c7ab0f0a2b44649898a81630bd4369861d08521e9c3d288f9126e06440314087889a021c1d68bcf0b6a1e5c05f89eb087d021e3698ad70c3a1e9c4f2863d00de240447c825d16bd016e30e87a70f4a279449b863d0526227c0c9890080b3034402c8045004e00c416280c300e209ec13e817902b203a4058813f00b603ac1d283ad05e2021a058c15702b2051402c8619020e03ac17880b1075a2db433481fe8163186422680c30162021c1d2843f019e0e8c2a380cd0b1e0d6a083c44d018602fc424843f074a0eb404340e980e2055c0ac81450186186408380e9025e21241c0837d0cd218142ff8bcf0ac202c2074c14501d1041e0388145018604fc074c0eb05e2124420b841d1a8e159405840d1858a01c413d8177065903361c0860706f902c656b861d0f4a24dc3d689570f4e018c65640878066009456b861d0f4e1e9449b808704ba24bc3af834700c6326c205800316d5021e45e88bb0f222232031c033004a1c3412e892f0ebe0d1c5828c831936102c5b58069012e1bb44b38b2905d207a45ee405b889a10fc066827c808b0cc414180450662113401882c50c321b9c13d80d1019a016c03d83a914162d945a48411083a0ee426a810680b7011416286e7019a0cc413d813f028200c422680270922002c21f864d074a0eb41b8837b0c8a01c40bc815915ae32c4117861d0b6a1e7a022c04500620b1404386430522159c19880270c321b9c13d80b1040a169c1968cff07ee0fcc128805b075a0884283405b82be2b5c588861d0f4e28842678923185901160188331058a186432886e704f602c4240805b07e20fd41f582510536057c1988027058a186403185e30c3a1eb4575807102f203a46168d6b0402121c24c804485370cc401882c5010a0eb467f84f10a0e158c110c2210bc20df2128c44d00f60ea45b283b70772033c505841d0056041e2838546810f0cc41288087020d07e610d81f8852f0bd418e863d11890a4619884091b3d0a0e33284090c9909fe0128219164a37ba113c9b71516235a073c2e305d203cc073420186761954316837c8387224428e88de831311840c2c443136d009e1558026822f00cc01284690af228bc31c87b70e1e2a6c08b4087870e08041284027806222442218031058a009c04380710312227c373809b0386186c3d389a7006206120e1c2c5006214241138ad6831301c404380270312070c3d3861b0a120b14113c3ad14c214120e1c189006222544f28a4914ce18e444d8c7f0ab1062601888950186225c3a287a70066009444887d5112629245338004830b22445bc8892810f009c162827b005705e4038402780620c74446825d004e00a60d680310662227c18e888d065e0bd401487bd005616845628c2b113500ae508861b0a120e845728897122e226c2168bd106e900a66368890804f00c4198889f035a0bd44488027113200a430d87a713ca31b2014c8950a12145c56b889b0ba210b42c78374804f225433984ad18d50096015882b004a06044074025810e20dc012881b0052146c413802b008220aa012c0290a12021c41b851b104e147441981c30356207c0c4880b088e187c015882b150e021c41b8447004a009c3d78a1b018e06141d681530136204c28285d716ca33420c4c0290a12021c41b851b104e147441981891026070c37c802b1056021c41b80290a36209c284870313ca0eb40a9822704a713f42824227810e20dc014851d1066146c413881f0ace16740d7883a8387021c155883683132a1c6e8832c8053021c41b82ab010e20dc014861c830b021c41b8025004e111c37e4029804a00a43d689f7036a1ebc50d87a5126e207c0438837004e0a5c050829510260d04221815f102e206c18e8025004e0a0462a809b018e202a0c0c531021b0eb448f4087805620ac55b8823010e0434419866710362bd4411410d8bce00ac415810d103605fe296801f961e007a086c5e706ba19b2043c663030901061a08c0c805700ac0208087021a209c2878dd9101d021e0158041010e12ac5c18826810f36043bc86e9021a05fc043817f1b02) (ReplayFast.packedGroup 6 0x252402e86530ace16746288b110c26102445640219a2225945618b7b0b3a314416585c511ce121c010875f1aee28145ab42cb91f6237419b88e8853b353444b405188ee0142143c341080908a61338c4703a506ce45680a91105069e0b5894a834b06940d38229045629fa0adc019002a10e20a6cdbb0b9903c665c843281330e4c53d4087812603c4072400f8896003c1bf801d82b600ac2438829090e35445578070801f112c0a6815b001e00ac31a801d01321afc0434099944e021657a88ca803b05340ad844b001e00ac00e846515ea233200ec14d02b60214225800f0056121c23984ab013209945138af50fc221e444783d1088a08cc3a38043086a00740538106813312ac0a6815b001e00ac35f83c70d810216007853f0bce00ac31a809912e6021404384ab090e196c6ad81b305961e6a0d9c4ab061a0c4c4478255053a040e0b581b2801f00ac24386350c3200f40818865050e003c2488a350fe21362143c63504aa121c2398de108de11140548a8d1bae0a1c4d68a9117fa269c26281f5062a1d641c688f482b70b9c01585b515d905360c0802b090e056c0a68545083226a46b64419890e112c32d86331aaa350c2558541078f11cc57a8af710f1056e2a289a9005626ac360414d829a0f1c2f38b3702b6106457a802a88332cdc4d588a282b712fc239802b090e2bd443c815b0fc2111405487430e8e0954548870f0f7a375c32b854b01950f1e31a841908960dfa0d6c99915c60e840d6438d84320f820bfcbf7100605fc5f983c717ee1b4c471838d11f22404255817f0846375c444865b013237c2211c255078f112c0bf88b3144e345a0bfc62902fe2b621e0c267076708640ff43b185d207fa1cac40103a6109a1c6c44b1a2e0dfe23284830079088e1118c3e86e71bac0ff4201814602ac1004237856e08da184c543085a0f02165cd7d0f790ac609786f4846f146c0b589b083bf0c3c685877c8347192c593864c82272c24473402b8056235a026c5c103fd00ae015811307f201e41a38619009a0ecc1bf41138c3200ac026811306e6068c50b83b31831068e30c8663034500ae47786d30056239408988930fd208dc46481df0546229c15885b311ce12ac2878233147626846bf85cb07190ac60898102846f23bc01588e50d7e23ac39982368367259c0d9423782fe239a089caf111ce0ac468e887d0596232430c804d11ae06ac01588e50fd216ec089876d0ede26bc50d86ff15420c2403c83f9114d044e30c82b1009a16ec46b8d1d10fa0b2c4648113005623940d587e9046e229c1fc8c04846f16ec222847108ea142c1ca8641046e03a421184950cb6278c1a281d285970ac416889be85631b4c089c8d70226347443e4113822626ac4534113888a151416588ef05620b4408942b191920ac430c82cb11de013401588e503561fa41ca813b142e1c743ad84a916021962165c0a9086a1d1c3de82cb166e29f446442cb8056239457f88ea805700ac46489db170600ac4648667007900ae1ae87e9078e23bc23f88eb142e00ac1d888a7080a19640c585b510e100ae23f88eb0a6600ac1658893078e23bc4738973085d11fe1ae8b83078e179c336442f914e0d743f48a1703261012015c35d17060f1c336887d11de235c21788a70b66239c015835d16ee285c61788e885970f1c47787e91a3a0b2c4538a4702c10b2e29d82cb13490f1e1ae807d158627fa1bfc3471865068e476804d06fe0cec0d18b1511d1068e6f68b3b06fe0d441a9800b0676159c1fc88a70646136c54f88e508fe041444985cd13aa068c47385d918e1074620880e8839f07440e783c687af0f3439b81fe84870da40f7824283d3229c65888b88003144400085bb1aea195a000c5110b762a6c000877f06ee28443c6861b093217ba000c5110a32267c08f81910e7607fc2dd882d1bca00043de8775142220c4142861c800318ec31c80fd03d20f5c22980eb00020f2a28cc4b30b762c544fe82110a3234ba03acb7300e9059e0b383130b55156e3a2879c8ab3241415088ac8a8f15c4006453995ae2b3a295c38f0c7101d603a89048a4f0a844e145218aee15d407445199a821e32283cb5b1b562272280c17918a909fe3ad827e89c308840ee44dd93ca1c8c66f425184a21b22185c30b02710de61bc88da89b714e45be44d9822e23c226bc96b126e2f921e8c7530f7a115c22a875f07a1080610080e889ab074c074408798ae021a042c08511e1124644b8733112900ce019857c88a300cc5a7415d80662da2012c033004a057200dc0250066006a002c0250066001209bc033026d1076012803314a9106e01280330835105e01280330fd50f1e0198025078d0596019802502c910460198025168d06ce01281b2881700cc0128b18880b0094019860083bf009401981de80db0094019806c88070094019840287d700cc2bd43e1804a0f821f4c02500662b7a1f3c025006620421eac025006631ba0b0c025006605821e8c0330f690036019800c82df00cc0b743b78066250a11bc033004a08da1d1c0330b110e7e0198dca872b00cc6dc438d804a00cc390401d804a00721c3c025006616fa1bdc03319210c260198308848b00941224375806600946c34371806600943c340558066009402a436b804a31d21adc025006613821abc02500662e721aac033004a))) (q (q (ReplayFast.packedGroup 6 0x23944ce8893032623bc01588ed0846187c3d689f70f4e27943f48b4513de337431e8c99011a0f12113c5e702260b7404888e7004e109c132835d168a27bc38081d311de00ac47684230c3e1ebc3ae87a713ca235c36989250c7a07a60fb87110e7a0c5c02380f50b6d044e04888e711722d144f78a9d022623aa0ecc423005623b42bc8a0703b2138a0c1c31d050209f4161818282270244473802711de00ac4768423084e187c3d289370f5a255c3d389e50fd2304c3a8853308fd024608988e9012206b663f88ea8123139401388ef005623b421184270c3e1e9c4f2811304ca0d743f4849111ae1b4c49283e9193210a419e808d81f226da013c0270302044c474853b11d6009c2488331085e00ac47687e911260aac31187a70f4a24dc01488e5011a0a4443e8071012222e44fa825d16862c14644896701720ec2048c3310c9e07841a884c508b62d94330408d88be00ac476811311d20cc4217853b11d6009c248802911260aac31187a5126e1e9c4d3826511ae01c421a809b191a2be41d68cff09e21e8c33081e9098a22e2014c02900e1009e08988e90a7623ac198842f005623b43f488e70a8216ec01388930556064c31189930f4e1eb43d288e5134e255c49b84d71546251c3c584f9069a117c1c884ed11ae28d421a808d012208ba013c11311d214ec47588e70b7606b4472899d004d06b63d0809b0586044c474853b11d6239c2dd8541066210bc01588ed18e612ac01387a7142a1c8c0af8a690ace134c237845f044d04962bb83050ef9044e0d6842707ba152401588ed001221f415681130c460b0c3d389e5055e0a5c47783310cca29ac09289c6852f18d42b84113805623b4004887d055a109c2a488930226239451887a713ca0a5c2b888ee852f109c449802b11da002443e82ad0226239451887a5126e1eb44ab83dd035a15742a4805911722c240138b7f11ce16d40c58e0482270f74089872d11dd044e01588ed035a002443e82ad084e188c3d6895707ba224c2ae8635022600ac476800910fa0ab421386230f4a24dc3d389e50a6a383c1f885b50baa14143d18dd1150e1b4c2ee802704460a5c26282ee835b109c1ee855d0a9200ac47685090a7e15bc47784230c3e1e9c4f281ad1126146c46b88e5035e383c2b38252835b0f742a4855d0a7e15bc477802b11da108c213861f0f4e279416181ad0ae31b4c2954427805623b422484268adf016445c8bd1145214fa02cc66500b2023a1eec8eb07ba12442a043dd91d6152413283dd066210bc5c2856f0f4e0ddc58a8b71067622e40f48a01039a258c472807104c614046dd43dd84ca0d74477854916e20f722b7c02b0c3623b22aec3a5005623b41d6800911ce150443e8449055a24d22a2c17917bd1506473802b11da14fc28888ea8a7f00ac47688e70a1a145423fc47f11c914ee1988aca8a672794202c45908150fa612e8347084600ac47687e90ebe28b430f848b09121e9449b8c8307d20dc20a8c30d080a09540a8451991d600ac476851d0a22224c49088e681632c1464380b90161142e12a8c8289b71eb44ab80fe89b333740ff44c586a220321eec02b11da108c30e87ad15d61e9c4f285e70fd223a45c2856b16822b6c6978c6301fa07bc1ee837a8923179c01588ed0f5600ac476851d1126120e16181ac88ff0abc44944238056108c476446f805623b415382ad119200c443e44678956180c20542c9914e00ac15088ec809f013c12f828e838f0b2429e81c688cb03e41bd442f805623b41e3c44311ad0aee47387a71446279412a842f164600ac47687a5126e095464183890f4e279467389a70fd211940ca89ef03fe0f1c5df82ba88cb1fa401588ed0f4a24dc12a8c8307121e9c4f28ce7134e02844f781d303fe063c07483c70d7218e45df83e3160602f2217c02b088623b216fc02b11da10bc16f87bc885f00ac476847b085e2a3c453442f805623b423d89f911720f4c2328299057e21f4193842f11c9119601588ed08f6187c3d389a70c7210c61f18432885f00ac4768583073611ec31c87bd0ed2284452b8cfd11ce06044494427801221f20ecc02b11da145c30e87a70af2109c453816b112606040ec88e6884f23240f9802b11da145c30e87a7134e1fa4132800910fa111c59e804301d20dec12e8c8f098e0dac04f843688470a8415682a7114e21f400488c88833238c4708a8f118d0fc640e84ff0a0a05e427e8cd107ee137a14dc2c3145509fe0ba852510c107f650882cb04fd00b6236802c821f1d6c3de8b25094218e431e829b07be0cf2082c90d1532222202cc3290c9a0164087810502b207f21e8cd791c2500b63a987bd00590f1e1e3846d08d21f9407543c78fd2235c23d80ea83730af428a81930c3a24e467040138026005c0dc43c583a603a41558688871b0a9c1a0805313ad0dfe03486f486670f14233845485cf0b3c52c42cb8f5e1d7453140219a220b2c173802108610b9e0108d110b6a0cc44a4832310aa0fc46bb860f049a19c2165c2e70b8a0b2a173cd1106662b0c5bd866506fe352c173894900ba194c2b3859d18a22c44309840911550b9e688866505cd0dfe68886650b6a0dfa165cd110cca16d41658d4b06ff09341678d911292168c03042cb9a222b0c5bd866503560b2c173c5a30ca60cc419188550ce235da165c3330cca) (ReplayFast.packedGroup 6 0x3c3fe42d1801e234a159c00f12090aa600782d8854b003c4844295801e19a2141c00f0cd5090e007890c83cb003c47041d5801e22c20a1c00f110d029e00788fe8113003c47b4079801e243a01ec00f163e0a94469401f83221e2200ec447086610d405383d4801f00740078079003e022401e870717410226044801c803f007400780790896007c3198a271741007e00e801f0896003c03c8243028616a45d041cf93a2000a0bfc555039e154a0accbfb0005050e168876a815b05640f2407d86e60752007c0ad02862b0c0bf800f00fa36b436a424382fe003c68d4143800602b40a1421792a2000a0f6cdad15d9068e576800280fb07b4007817f158602b403e82170cc60c8c16b81a2842f01f40f6800f02fe0fe456180ad042e228c46788d1111e095457082d7119501f60f6800f02fe01f40f6800f02fe27cc05683f90006085c45188cf0272232c12a8d1d095a375c43c421783da003c0bf8ac3042d07b600f81ec842f02b45b989a0841f195c6bd87690835007e55b852d0cce007a0f6c8c7035b2bd40014147890e000a09cc461118d02b60388003090e2aba033cc470781014e03c88c2808f05ac309823704de03e41f5402b81d63302013c30d05662a3c30f877d08f211dc508857700aa03ac68283430359000e0138a17005623b401388c9008e229c02987a514121ec434582b31a0a24dc3d38a23134e1fa412a850b03da07fc001887d11ae0bdc5464003805623b401388c9008e229c02987a5126e1ec434582b30f4e288c12a81ed0a161964504830b1a0a1fa4061828300060b5446b4053805623b401388c905662edc46b4047804e285c01388c91a0a019c43e80530cb6196450480ad008e23ba056c027119204ec01588ed057e11243f4861f093628b43d787b1061e1d743458369041e0dd46848b2a808f009c464813b005623b415f844904ca18d430f87af0f621d74345836906ce10440f787110e7a0c6c02380fd16ce12a2033c265004e030c50b80670c6a00ac476802711920a9c02987e911ae110c4f487a50f6224dc3458d0513ae19645048095136e11d424b847104860e3204ac1470d5e025405680f90271025604a8bcc828f1acc0e987a9042e0a52033c02b11da009c46482a7142e1fa447788d70da6110c4f48925145a0b7c1658ced00ce18f418789d7141201b41ba8ac108a1019e47786d300ce18f2029c02b11da009c46482a7005623b41e38053004e232401588ed05de23bc19f861f0f4e1e943d787b1059624dc3ae868b1542051c03185b5004e232419f87e902761a141b484a905f20bec118820f08420aa4475859d0a6a18320a3c02b11da009c464861f15662a843d8868b00a60b2c3d388d7067e1fa4472830502761a141b482f905f61044074839b028d0c1601588ed004e232430f87a5067e2a8449b805305961e9c031ca0904ba018c001828280a7009c464833f0cb6009c464802b11da014c17c833f0fd2122c2448493092e187c3d8868b15420da410781ff05ee235a029c33f00a62aca177c02711920cfc01588ed084608b617e849b0cb5075e224836f100905162638a24811f075c0734067805623b446b844308461d9c5db87a7134e10cc211802b11da009c4648bb70f4e0c3c221839900ce0514038406793ca18e42c18c8107ce26da02bc25b0441009e01388a7005623b4211842f0c3e1e9449b850b0056023c47788ed084610bc30f87a713ca009c453805716961fa447480511812012c3a0822d01d61ebc3ae81ad00ce122c65b41ad844e12240ff405780ae239c0d6822d811e23bc01588ed084610bc30f87a713ca3054116848b011e23bc01388a7005623b4211842f0c3e1e9c4f28c0f19122d2c3f480eb09b108b65a2802b011e23bc4768423085e187c10c8027114e1e9c4f28c0f16961ebc3ae87e9045a0aa40758477094108b664483b2844f1e9c4f280cf0cad065e5a281fe811f089c3af88b9032e23a454d865b11d60cec0474227845a089a0a7c14f01cd089e11388e911ae00ac4768027114e10bc30f87a5126e1e9c51189a70912122c3f48255190607fc17784bb097236f416a822f01460e5c0f9827085df009c45382c984aa259a113c05711ce00ac476842f0c3e1e9449b8197117207161d687a2832f0c8c02b88e7005623b401388a704aa0a843e1833b098a17641d7866109fe062c284893a80af00ac4768027114e1fa411388ef00ae0c8c46b844305920cec26283fb04aa0a8430f87a70f4a28844d38a23126e30bc6cd828f11d2062c0ca8197140a122c0ee8dbd0d6e0b5453888e51546071422f851917b22ad405e42c9805623b446b8443004e229c16488eb0a220bbc47484b304aa153a177c22711de015c19187c28593089c4778057011f1994191864d16ae023a084c4f309f212d41d34057805623b446b805711ca12ac28688b9004e229c0848b6f0f4d08b601382c8821300ac56388ec80af235c11388ef004e229c45c825709ca00ac4768ba10a7a022c47482ef0a2223ac332859d049a015c03085e5149608b44a4805d0212194a177c4b30577110c2a7422791ae00ac4768423176e139401382bb114d0766189858109c5044e2de838680cb109403240918c2a13b4046c0b906ad009e11388eb022602442a088e7004e23bc01588ed0846109c30f87a714420d7446b86d303b2)) (q (ReplayFast.packedGroup 6 0x4c403f40ef854201ac6ce8bd5115603bc17a8a9d0cb2228419d87c280ff2af41f4406b854222ac07782f500fe14cc1c38391053209340e585090a1a0fac01d822b02f600bc035860d028210b402e41cb854222ac0e5839910aa04c456383e882631eb44ab813118ed072e1c382a101de0a6429983910bce030c1ae854903960a8c11888b30c361e9c3d789e50eba27bc5a2870107d209060c8878303a611cc0d781f703d2161c6098213858e34220e5c387054203bc14c83910bce1f641ae83e908862b1c11887a70f5a1ebc45989e50986255c3ae8473035e32ec4f78b450b0a074c074830703d104c6142865880c308ac03040ef854203bc1c38131034504ce0c0838681df0fa41c382a100fe14cc061839106ba0a6412681cb088608c445984730c7a1ef43e08a110eba186c5dc850901de2284109837d026612a4210822b0c19084e1c3839100fe14cc2628353085503be31e87b7168a1f043ae870b068e09744978b2905c616d4109860d03a6108436584a901de04f2118c24d0f7608c20e5c2a10722072c45983230463135c45041cb87d2110c1c38391049a01fc239863d0f7a1f04508875d0c3614240a3810b8cae2aac250407f8a660e1c1c8829900fe042c12681ca840b0d341a782cc839b09344b286650575072e01d854319ea08140e5410b870e042c1528003090e28d40c080a6833f051c54d410b870e0a8403f83eb07d2042c001413183022f52085c337063d036e563844308c22a0a03fc38702620a8403f80db0b162f546ff8299007609fc03840db80fe0e1c09882a11bfe0e445e980d710a901fe32c83870a7a04c41508387068e22846ff823107220a6406d8d9d016a060409f814100fe22aa06dc03b049a168406b802f02820c8403540b5889a00ec10380db001602d4085806a826308c41c383910532075412a829f02860924126859d0b42167c2c58243028209041cc81430ace04c426280530db21b443de86590aa21aa2098c141049a159c1be8385064217ec32d8053090a1b4409881cd0cb2002c0cf800e8493075414f8143072209240a082e48493092414a8243054a075412a823107220a645a282750702073c1a3805306420b96562807580ea068a13ac5670676131458a865b0cb2282402982b3090e170c0c781ff06061b6417286d1158a1b2437587bd03ce03b42f48ba904e90b9e19d81ce849308c41c881d5053e050c2d38141066a075414f8143070e0e4414c803b0a7a01ac0058207817e113452e4131827e2bec05f82071b5204c206ac03b0a7a0352118c2490ace0e1c1c8829905ce0a940ea8255053e050c29e837f0b260e6403a803b00f606041d4844d014e00bc1df8231084217d43cc878c86ff14f401d817b052a0dfc2d883f307ee1fda1bfcac50282051c32d875f0676014c190838085cf09241508567070e0fa422182e70b2622cc0d787bd1422186c0c083c085cf37fc1c882e7070e0fa422181410492367415085671baa0cd428982310e560c7e0c088aa85cf09246ce82a11bfe0e1c1c885a7158a22cc1cc80011156149401d817b02e20eec02e42bb866a0b9a124c5a10b3e162c1cc83870a6e0e44126807b049237fc52f802e84930a640ea829f028605041208a5f09a5090619d834706fa0c7c02941f18916122432a85f703e227f41bf824083fb121c23181fc8393144415d407f8a2237fc226838700760e4414c853d02e2313403f83a5001609241f481c917e22af2289c299070e0e446ff803b0a7a01ac0c0802e8457092c2a1824d0456035c017442b8a86093403d842b182e00ba1d9c5130a220b6215bc265056e0eca299cdff03aa0a7c0a14531869a074a296c0930871080e22a8bff094505e60388179040501de10b8077028e2e2404445198d4e152c32b450b8112141e29284e289e716d426c4217814e085c15944e3962601c226ec1cd13a501f6108807c84fb09f413d80ad9b7602b2129c52302a60eb412944d9860a196225dc00f15d90bc6243810e844b06b416840ad85e2089405643ab8b8e27b203bc2b300ee085c05343178cca1dda03bc4bf062e135c02984bb0006121c0388529075a060441c83ab0a0a37cc2da82230cbe01dc191830489af051c3af44d3985e029a263c30513a112ee15982a50ad2022225cc46909b90a8e0ea84431149091e15382a305b10906120824688df0fe4237420d841a01c2000c56b000112462f38078873f11a43b0401380260e7a145c96b051511fe150850a82cb2d440b2446f9bfa306a22dc4471679112e4b48052885f2e041214201802a0802040c3e3010101de424807682e314f40b840d78a62035a1eac01907a905be00b816e884f32a412143ab8baa0eaa0bdc53d02f510965c68242884726ec16b441b8b2e385220cc9df054910466fd81d487f7382402943f99876090a1f8cda503a90fae686808887d335cc0f243e795a2090a1eec81501110f1e3d982d6878b244c0f243c1922a07521d9cb5b05b10ec62ad861f055a2202007c00f16f504160078104875f003c20c4399801e15621c8c00f12210e1e007850686eb003c4104045801e0112019c00f00650dce0078bac86df003c32e4351801e25c218dc00f18910c5e0078a788617003c5f74305801e355a17dc00f19290be60078caa85df003c36342df801e1e4a16dc00f05b50b66007889c85af) (ReplayFast.packedGroup 6 0x2e5c00182dd010e236211dc2bb00d608ea15dc2a9008d08ee00182dd002e029422180870c3d012602380170476087c0238049002e102462a859909e2274c4bb84c48093011c10f80490005060e0c1888a84e3288c4d382551b7a153c13882e88093246c16e80c3165a021c448804911490aa600480168093246c3d28cdd126e1eb44fb8517002e0d7431a8255071205ac11b81d30b5603e4388831903de0124009421f802e011c10f823b801201aa10fc91b00060b7400b80a5010f110c03ec7a7090e01f2023c047010e135c4604087808e021c26b88ba810f087c0238351028e264448d87a712a61d7c001807d88c22d140434047843e005c191804711ea226c4ef868d0f4a076c46f4047808e01f40cf88f280fb01f402380170646087c4c8891b0f4e1e941bb816311ba076e00181a788c20d7a0b1cb150b720cec26e896280fb011c16e821f13220dd400b835d0c6a0aa45cb87a7144601f43fc88f51206226c457831b06de05ac2a3407d843e0dd45cb87a71442011c3d7875d0f4a24dc3d68aeb1446269c16e8991002e0d4413e83a70396122c244807d176623cc43f88a9112a1964054823b069a0c041c0407d8f4e0ddc510837500fa2f4c6db88ad0576222c39c8cdd0aa626142aa816902c6100a03ec7a7144601f444c81a7110503be00b83230c9e03ba023c147008e000a0c1cbd50d9e22aa023c21f0a920b74557865b067603bc1e5804711bd03be00b893103b636ec0c1404786ea264459683510c36086432d87af1436332c3d38a2307962364452889110f63564077834f04aa24fc0e982e9008d087e0a3821e829f2a745bf8b0504ba0d1c0a7421f87d2005c10f82c30dce36ec1738930843f0f5c10f81471a51087e16e8017014a0e14001407d8f4e28842b485df00f9072e1d3806b002e0d7431a8a9b110622b412a821f19162aec1b181f303960f821c2c35100d6187c3d7875d0f4e1c8c1e5848708c22a6c10c833307090f5e1eb83eb00050fb647a836111f90fae24383e99a46195c2da8a9287af152400b82dd014a000c1e5c35100d6187c3d38461090e0b2c0118087810e195c362804c815b005c1988a15015a1b9a19cc4871a5109f613e88d885d70cc43664271802e0d7431a80a3072e09c40f9831884fb237445280a5182109464d3808717b209420a2c20104e613040a241fb85b609f20d6c50d1199019e2308023890e1e9c3d287af0596269c39183390eba008c21984550432311c1c583d6802f000c26382eb00d6000c0d68549002e179c03387e1118e04e43aa88a3090e2efc30f82550ebe1e9c3d282cb12ce021c19c84b7096a0942033c2eb035a000c00b85490bce07ec035861f0f4a0d64133848708c20ce4544806685d7000c5c782ea877f0a9c3aa432b8c3e1e941ac8d55066e1184165833885d7000c5a982eb03590b564f487b10d160caa02bcdbd0956143430f87ad12ae1e9c5108603129e0d840ee82d500ae05b45364361895614342a7432b8912122c0c780690d721bd4183813b092e1ea44db4327919622d4466850d095609742a741ad835a0892011c4710045019e230848713a2019c13386c5010e1d643d384a306c2187a043c9a7010d06b600181ad03f7110c1ac41ad80062fec00181ad03f61e9c4d383591346005c0d6859d15ba0e4c54a41fb802e167430f8df705320e44123832b064e0fd40fd43bb888623720d6c1ad04490ea62b983fd099d05a6256857302d106b600183a9035a231c465833708861a3446683b58302223a043c723086a021c22b43a98006051c00b85e70f4e1ebc391875d043206b446388cf02720ccc221838589420b2c1ca416982d2133a0acc1811aa5030608a8aec802f068c2da801680ff319c03f84a2802f0e140608158802b006400a8017196a1f621d3c4230fb10e6617b84a882430ddc510867d024209e21c2c76300050e066de82d480fb1eb457587a706ee01f21bfc25b07aa1fbc268437182d612b431083b50f4e096412d8a21134e177c268837107a90df615e8c4286e311ac5f640ed8ace259426784cd01da0bfa145c93706e236846ed828f09de13ac274828a86e324dc1338c8306e10d9e3d38da11a7635da1a9c7cb11510cd614c806b1456091a194c8dd095a2362190c0a70b76136218fca0d1136359c47e430786d2341c1b3407d929e01f2181cde713410bae19480c100e2078429742e5854e2c5a060c0c100e213dc0f083ec803f007c2e742e388d61a0a03eca9b162a16e41ff811f00f9015e12c805685c331fc45542bb915222b46db8411104901f603e8962848f091c6a982d081a30b5c0ee80d10e620e9c27d42a185c2115a0bfc1e50a9201dc16b869f0d52197c3c08753069615540bf846b01990a7e42e8052850b2dc402941fb8a6e07ea095c1430a6604ac0ea427f82a616d40d142758aae15542e383ca81af11a4426406b870e0e44035824d0a66035c2a18249849600bc0cd8070840f0bac02940b58a8605ec02e8141016904fe09f8206846312cc115c473109904ce1c08321026507066d181c08267113401d8ce280d701ac1528003090e04cc0f1ca35014d072e23a8471063205dc389417599ba195c0f18658826305d40ce8d96809b170c02640ef99ba2d14026865680ff33745a286570b820b1a035c38703020a840358d9d17aa0f0445580ef0732)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb40064015802a0acc0458035802a00d4022c4d700a500d6001800d002a005c01a833103ca11840d38743008a026c21a8351052210242cc8481172a01c2022c017090e1b9c1628a0501dd00d600a8373056601dc044800d006a0a94142806106ea005c198804502be315413d82811b7628041b6895d0165011626785a502c500d600a81e500c20b6416b800d000600d42308487008a014c14f86a90d3e17242e387530666037c066845508ae0f2407180e100660cbc0c68154802b005c0068049002a00d429d800300c201645c7888c80b30aac24389d10ebe20d46d787dd004101260048350806b005c29d8058801b003400b8035001a01d4024800d03aa09542ce805f0006094c0298487012501260068017006a003404481d500c20b6415980830ef6029c29480491472051c2da829e8127031c159408b80be067c152405f802e19942ce808a806b017c01a408385660b64044825515c20a92024c0170cca01c41d68a7309fe022c52f85fd0105003600b80150cca00342ce808b0006030403080490546094c04e4049802e0054332800d0b3a022c0308869002e0054332800d0b3a022c00180c100d601842438671106a0e9c01088b6801b000c00a806b00c200340248443090e31fc45288d9112223741948c4b04aa184c28c87a48093003400a8061174231fc035861f002a179c024806711b90126035861f0f4e288c1d38061002e0d7431a8021114a2364448832904aa35642a386128043121c30f86570b8e08643d3872308c2062422b8455059605cc04983c909c1003600a85e700d6018431a8ad70042152400684430fca229446c889106f2236c12a8ba11c0e184c6ac8193023608dc3d685ab07c627dc34480f9074500360308ad700d618843d38a2113961ebc3ae8a23002a00842a485e7002e0d7431a848700ce2e8445288d906f23564267895b04aa0f6c006402180c22b5c00b848715da034c0f6829d18a2215401080490365034e57680db1b59031e053800f096605fa060c0170cca01844be8cf101a6252204ec6711aee2bb2045c777002d021e6e287528107005c191808b098a2d540054061802e021c332809d0106018204ec0170cca0cc450f89c680c3005c0438665013a073403040ad80ce186a04ec003010e03041a88181013a07b40c08087162206ac03580ad06a6031c43f8deb0259031e286803f110102b60358b11002e18843d38a2112ce37ac4288317015a096c076409d810e0274060c017049a150c3328a4b0c4d02b619b88aa813b07540f2837302860954096403f8152095435686171bae26bc50d86ff08e211d421b894b02da0bfc01f80b9018d022e00b8323098a0e0a01ac035002a021c1528003090e022c0f14035802a075404382d901120a9412a8035014e064c2558765147d00d600a808705be079400b832300d6075416c808902d6000c24384610256113401a85d9098a1f0a01ac3ad06ea2f240c582230aca0f0c2068a7708aa0ee43a980350dca06d2043c181002a0a9403fc0a7146e000a03ec2e901d602740b682728093110c1b8401580920aa4001801511be01f448184610886121c45787f900d6187c3af82550f4e0b2c0b98b8b04a101f60908015802a01fc5d0806b00fa2ce41dd407d890e187c54d807d11b9005603f8ba1002a01ac045808708860302043c4870c3e28d404388da8117164c2918c0315ca371c2ec83a10f8e0f3c2b1407f836200542c9853d09c50126024888513be0ab446f861f0f4a01fc04588af0006005c19881a70671022e156861f0f4e269c46f8c67000501fe02489df110a0ab430f87a71446269c46f8015002e152403f88af06622a8c22f8023000501fe054899b12960bd40c84049802a012403f8003002e0cc419c8239015a0db41768dbb04c501fe00180150b26121c32b8a350b6a083404585231a3d0126001804906a201fa024c04900050646551815f08be383415a4049802a01245d083511322187c24386570b6a300c04381148093005400b82eb009201ac00b83510c3e1e9c3d287af144624dc3ae8003090e34a43af81cb014901fe035861f0f5e1d743d289370f4e288c2438aed0ebe072c6f34049802a012403583510c3e068c0c8815f00fd068e4528bd5125e011a03fc06b04aa187c3d7875d0f4e288c4d38015002e0d74137827305ea03e4551845f00062bb4243807f0229064600a853d1b8d01262c98506808f021c0014015802e011c00480150092230412e8d2d11be110c0c083ec802b011c00b8009002a012445d83471742267c0c088f0802b011c00b80090029053e031892e802b011c061804900d6246c3d385171442288c00a87ad13ee269c31a814f17422114679888d11420fec2d5839716c636f4012414f809201ac48d8851032206ac28b891b0f4e288451180150f4a24dc3868c8919ba326c0e981ff03ba1c4436286df029e22841fd8271116d064624389d10ebe021c6d74049808e005c004804911ea064448184ad00d622bc12a88df0886293c30f4191808e005c004804900060486035854911be110c23080230c3d012602481211766068a090c049008e005c10f80090a2e0b7400b806b172e1e9c510827d010e110c28b891b0f4e28845118015191233745a281d3032207fc388873b04e2048445641b1830206c2024c047002e0024024823b06ea) (ReplayFast.packedGroup 6 0x2fd421e88db0f4e067c30e41bf8a92179c45b83fb176e06d6033800283670b440c9828680a31e9c4f28b4b00a106c658481068347136c30e40cf969623ec028cc0900a2033a047c8ab01c222844288cf9068e2dfc582854903d6023a067c0e9168a033c32b8659091214c20cfc43d0e0624bc2748b7e801b00346f1419b801a1092082c00d0209066600683ae824f00340934197801a35120cac00d174506460068de0831b0034634418b801a18aa0c4c00d1be1061e00681be82ff00346fe4175801a112a0b9c00d085d05b600683f882d700346ea4165801a346a0aac00d16190546006830a828b00346994135801a331a096c00d084d04ae006846e82430034651411d801a0bba08dc00d1a25044e0068be682230034642410d801a2002083c00d120d040e006829481df003414140ed801a090a071c00d11a9038600688b281bf003444440dd801a238a06dc00d1215034e0068900819b003447c40c7801a227a060c00d118902ae083821501471cc40844029890e00a204ec08d0525026e2c1809388ee2b3a047c195011d022e286861d0f5a255c4b687a7098612ac51089e500fa1ec4345808b02220d1467682b1060d022e28684ab0c0625b4233806906221bd406e842880fb161431d81f3099d018611480e900bf0c441de4059926e1d4202bc1750bed01362bf846d159d00fe1a08150805f15842c8860b0436093a015c8d1141a0152014c7af0eba1e9c4f2812308c6159c085402584ce0d6c554841c802f2b4c2bc891b0f4e279431d80fd19ba1eb45758517165a11b401480eb004a099c00b402995a611b448d87a519ba24dc3d68aeb0f4e1c8c51085790a2e07cc0f78a33130a17c430a84af1936005c0ee873705d21b7c1e68ac9051e0a4c32a845c804b18743d289370f4e2884075837b0dba09741a38b7f1906013c0cc401392361e9c4f2811c80230034008801305f201ac008802b001a004c044824300220a942bc81e508e618e43df8aeb0f7a1d1c3b481d505ae009412a8b4519ba020c00b80eb02ca11ec1cd80a308710096189816d18b9005e0ff804d080230f2009c00d0022005c68d800d0022005c03c801311f2315c45488f511e2110c56381d908261e9c4f28c99001a23d43d7875d11f21e9c4f286390fda03ac089872f0f5a255c165899f1912377410a81088027004400b802500d600a403c844300250096008801700d6009200bc06b001a005c47188d9114a004446f87e515a6246c23b84790f4e1e944f2893718b23224075847f032d005e0088017115201ac00688f918ae110c47a8bb70f4e27942278c0f193232241658cdd1bb9005e0358017002200a42218013005706041ba401780d6003400883f90052109c3d38a23134e110c4858801191209545a28cdd03fe2d8c6de896700fa005a014c00d116634e44574025801a01e430e87a7174624044c9865909560a2200bc00d10020fe4485861d04aa06043d387ad0f4a1a9c44f8b330ce2288451189f718b608d411b839701560092008c06b002e00441124017801a00440ea81e500520d4412a835d048602242f38017014e00ac16c8543049a0922015c4ab0466040a014c00d0052029c1ae824308e6075404482d70bce00ac16c8543049a00fc0a1803b04960b3c01787d30382066c6da815f030e25bc103403f811212ac01f402b895611cc119816b0a1e35fc015808312ce041c07586e30eb21dcc34986f10e7e12f45dc8c210b6e07fc09a80368057096412d805f07aa1d22014c02903a9005e63f800d002e090a014c00d0486095463f801780ee0dcc11540138c3e1e9c4d38a2313ca316400b8615011500460358011114a236400688e30fca004c46d850d0c3a1e9c3d687a513ca255c49b8c59169627bc0144013801a238c3f2818118fe224446e81470a36083a008c00d0bce018400887ed11f2315c5db84430f4e1ebc54789a713ca113c3ae863d0a5618e4189854908a20f8c68482cb177210ec63f80a911e21c041634011888600ac30f87a7144627944d380610026015c62c80590116005c28680111199015e006861f0f4e269c400890111aa28ec68280568057018404984430bce00341ae861f0f4e1ebc4d389e514461d7404d8c5919ce016436b808b002e14345f38925198a0b2c5dc8c7d005602a40ae84a8802f005c30f4059801a187c3d389e519ce31644d3861504b2096c02c83d50a1a2f9c219409b801a240412a83608127110c009408b8962024a009c08b002614a4086401380c2004c63f838f1249024e25780430289004e006861f0f4e288c36b87ad13ee269c1f3889f1666253c11b826f12ce2aec1cb80ab095e2d8c1b5801303de0802045c25500c3003445987d9115224942398bb708860b2c1c785850f4e1eb43d789e512ae1d7431e8bb900c20c4420582e080c3003445984730f5e1d742218bb90f4e279431e87ad12ae22a42c2838f05961f642f38c7f06a622ac4b6840b03a6304c0f4405f99ce11f4055805f00c1020e18a847d01562ff202fc31508fa017c21a4061948a10ca02fc74d0e8e1bfc3de8277099618fa02cca21134e27944a7896718b2339c1bf4035862a10a407d895880530e2420540178f4e253c30d87a713ca3164209854f04b60f54135895a802b186c00287a6801b003401a8017002a0cc401440158006005419c8035002e)) (q (ReplayFast.packedGroup 6 0x2e405d8515080e0d5a01bc1ab007637fc007835d006e2f541e088ab07e221d445786570c3a267c1a7834d09121eb43d781d303ba2bac4ab8a1b0d1e1cc40f880390212127403dc28d019100de0d5803b1bfe0d7401b80d1074e187c3d389e5169601ec6078c8900a233745a28c15081d014630f87ad15d614442dd899f00ca0d34028407b801e00ec6ff80d10c3e1e9c4f28b4b0f5e1d741d388fd0e0227bc12a8b4503fe01ec07584770c720f7c501800280f70c4c31d81f50a4d00de00781ab019e032c5f183a7006e1e9c3d688bd1182279457585110b761c045a58c0f00ca014201dc03b00f6038415b80c7001e034c49687ad12ae036c12a87a5126e064c14980b70766065432b84f9090a0e944e7407b8076030c1ae8057801e015c5ea83c1115622bc4458657172e267c0c9848b09121eb41a681dd12ae028a02bc38700ae01ec049c89704aa147466e803502ce2d14644840f0afe024a03dc387001e0ecc49685bb133e1e9c3d687af0cae279457589570eba122c2448b4b181e019403d83a701560b3203dc489091616ec24c89c503e207740c980a280af0e1c00788fd113624b428a825503262e443d68167069e0d344fb895700f500ee03581ab0186003c1ae80cf007604340ca80e101a6036c288899f0c3a09541a7834d0cae1eb42448aeb12ae07fc0f8878b014a125424c8bbf039212d4117403b86ba030c06782dd001e01ac00881ab00761f645ea83c1115622bc32b861d01a2267c3d387ad134e2794575806503e2108424a80d50c722a041c9833d01f210ec452405181d60edc02b403b86ba030c067806b01a2187c3d389e516961ebc3ae83a70022030c1ae853d0076113409f80a508e62a04165831300a23264166815d041212a4005842110310146035847315020c4c30f87af0eba2ee416587a713ca06bc5a583a7002212fc00788fd00a21c04109845081a3110c05240cf801e0344067810b823603fe0c680d281a3003c45588af153a2282067c851001e01ac0658037074e187c45e88c10f4e1eb43d785110b76267c4f28aeb0eba00d40328c0f0409032e00784431a620fea007c06b001d02f64f28c131686119a05ac4b30f4e27941bb86390aa6114c49940af87c60c3c228409780c207fc1f183d90d8a0e72043c89111ba14540d1406d916a22f41be888c806f10f44da402f8ba200ba014c521198603a2007c00f004f09fc008401f8c3e118c3d7875d1436284424381fd0cae08641658bb90d56007c113810e801f0044014802701da0b5c0ea80a705b206cc0f280ed08e60b64053803700da0acc03b800f096606bc32c87bd0f7e1d1c3ba878117b237944f789330422122c0688255175d01b62c5835d01da11cc05389ef04aa2d140418003090e195c10c85b50abe0f0c1018455010e0b1a01bc1e5088a0954076847305b2029c16b8037056601dc259884c806f2d144f7819301060d7423985e700da1b8c381894d01420d340e9818f0d1e1bbc35c8037017a1ea4605809717fa0c4c00180e9090e00b432b84e70d5101b62a484bf0bce27943918003090e032a013c5e7002212fc01480af004e01b40c4815080db110c0364027914a03743f288db118e009c448830d06fa14543d387b108522794345847908ee124c24f8beb1266342c228407b880e01ea057c029016a110c30f87ad12ae02bc06980c70a2a06c422181250c3d02be01480b50886187c3d389a714220d740088473124a27c40578147021d02be3d389e508e618f40fb8443134e27c425f85e7169602bc1ae84bf019d031607f8872816b0d742f388a501ba1f9446d88910a2a18743d387ad0f4a1ebc4f289f7126e1d745a589ef016a358c380838902ce02840e980e9048a1b2c23b81b7159e3424062813c816b27bc448851501ba0d742248d630e020e240b3807b83a609141364029805208940f2801100f6085c12680ed0a6e162c001848708e6195c08585b509721d6203dc24d0a6e11041a882cf04961f4c01d8157035201ec05a83a1061102be2f38549033100a62f38011005212fc047802700da034c2f381ab0c3e1e940718a3b01c224dc0c4865b05aa1892036c61f0f5e1d743d389e5134e004425f85e708e624944f882cb0c7a2ee40fb80af114633a4036819988621142057c7a713ca11cc4d389f1024a01446b040278c3e1ec434587a71446279445280dd0fca236c463819917d62d2c4f7830d004e28ec682847703a6114435781df03ea04ec057408f88861d5445280dd0fca236c1868341050e0e3432c84e9085100a604780a5002214dc221861f0f4e00a407080d3033e041c25982c8833f110c092c5e70a9206d2014c443049a00a400140cf8f4e27940d784730c7a07dc22187af0eba2ee416589a713e2113c0678051088627c4239845107c63424380843b01520b1a047c35d011e067c3ec88a501c222ac45088ad176e11cc22189250f4e284408781250aea27942448c1305a630ba0cfc1bf033e034c083811b185d06fe45b8bd7018222f445f8bb709661e9c4d389e50c7a09a44b3408f849a004429b81bf114a038445588a105462edc23980290f4e1e9416589e50e1a24dc4f7834900d2063c37686c9011d06fe008858b0a92179c0df8257033e034c06e84430c3e1e9c3d280670e1a24dc4f78b430692063c364811b160a24bc57e80e6833f) (ReplayFast.packedGroup 6 0x18e4665846900bb017445b406d86ea2b3a035c7a5126e1e9c4f2800d0f4622dc4208cbc80d328440154065801e00340bc8051001a0d44013861f0f4a24dc0e2817480bb0d5446f405b9ba2003a02cc61f005b279c0914027804e003463f802d007f30740a9403b8a520eb452f87c5089a02fc4e4843e805b260c3de8a110c3e000c3aa8a8907f5009e007800d0092187c3d389e50a520eb463f802d02a6141427e8567004d00b630f87a713ca0a5a013c1230005006e30e89e7195d003601f801b01a604440c6800f003600fc006811d12fe04d46d0401b807e0164007803b007e016401f8be100060034032802d05fa009c00d861d00b61edc3cd8cf6804f003c03282fd0bce12fc2a4897f004e0df4448825d0f360a2c3db402d801e003401f8be100ca00b40d5897f117e12cc1b3805c80cb003c45a825d172230bc447897f119d006e19f87a70f62006c4f2868b19a627e46238c2f01260d2457383e50fe9009e19f82fd0f4e1ec400d89e50d161e6c66989f90fca009a016c003007e1f7445b806d111a11a43d38a110a2a10a456789a7061e0c446238267147601840c7802d07c61b2429680e480c7236c2238880807700fc5f081bb001a12fc4cf88c10ff200ec28a889b038e075c442405d801e22d445b888d1562071c43b405b926e368466484e905ca35da02cc8bd119a2ed4116405581ba110c4a880ac807f00fc085803f0182003400780d3055e031c28a812d00b21e92020c00f02fa1f5a01fc003007e003c02080490c3d014e02d889a8083003c3d78a1b14220d7402480410d5600aa020c09300810146004800e80831e9449b87a7068e053a015c011005500fe006803f001e22f428a8511111a0abc460403f8c3a004445b87af0eba1e9c4f289a70fba0d741fd8bd7124a2a0416581f7007e230464c837b01f210d201fc011117a27bc1ae85e703d21c040e9403b933e187417987a70f62006c4f2868b19a630bc013cae707ca114200dc33f19d9003601d800d17c2006c46588bb05fa232c24d8d54803700ec0068be1004e006c3f888cd11b6010446d8443007d006e01d800d004e143430e87a70f5a28844f289571396006a013cbe1117a1f7445a850d004e18745d281b90f4e1eb4676895714de119a01cc0110f361194361400d801e00441ae80490c3e1e9c3d287af13ca24dc3ae800d11e222ec3f68d2511b2315c1a48b45082e27bc12e8b050b8a18f40468240801b187c3d7875d0f4a24dc3d389e5001a22f446d803f08b211cc6098b4501362ee412e8038801b187c3d689570f4e279451084ab0a1a0f1c03e80bd0019010617e861d05e61e9c3d88ced08f62794345845915662a8425381d106c900fe30f87a7134e143446d892508e61324219400d802218743d7875d0f5a255c3d389e5001a22f445b8bd711760fec2f38cbb035e27bc21481e90596074a01dc10d01a60304066811b0a1a12ac12e87010c3a1e9c3d2870d126e274432c8a09185e2d0c5bf8b0500d2063c03180b10dda1b242248bc701ce079c4ad40399906103a01bc01107ba00ae23182f0804f003445e87dd1176179c045401b88b202f2008c265001f009c01581d505f6003c01582a5004e0b440ea82d701da006c2728305002209540b08055097e17a4382803f0e3627944958a7d181e2b045048c9b0afe03ec26a402b8056006c013801102a6356c4e0402b8056009c071834100363034008402b803600ac0208010806b2b0402b402b804e006c00788d1005614741da402b801e009c4688391006a000a00dc00f004e006c19082a48037009c1c8803b00a200e40d5808f0c3e0e9c508802b003600dc4664051804e003c0c480fe8073003c013839100760c7c01c87a713ca288c6078a5b1ada2d2c2458cdd00c900ee013800f07dd00ae013800f005500de4cf8a35023e187c3d389e5181e2d2c0288ac100f5009e0358027001e00dc02982a5014e0ecc16c85bb03aa0b5c0768cdd0cb20d3c0f281930b7627bc05081dd00761cc43de87750211014e01b81e500a6050c01b80ed03aa11cc00780a904aa2ff41898083054a029c16b805d0fe6326202ec0eb0141014e1678037001e0a9405385bb020600440bd892f00a6028c1e9805d0cb2050419d8132814700dc07682d703aa003c1528011014e079412a85bb125e014c0bd853d01060b3c23981030cb2028419d80eb0266160418981410462107c02e81710566057c35140a1968a33744f781fe81270d2c3fd403584aa187401a87a70f4a27945118937181e296c049409d8e4a0e7a049ccdd0712015a01bc027006d01ee6078b4b00cb32240ff8c1501d5015e596804d09a900ee6078c9919ce03aa01cc809123a225a01bc00f007600dc08680e101a6066c06f80db122e0ae43d2893704aa00e40638193014202ec05c89170f4a27bc1ab4039806e00ec0cd80df06ba06ac00780d301b6245c3d78a1b0f5a255c57580e1057214440ca818d146a0d3c1a689ef03e2077424e86930e6200e403d8108806f00dc01d8dff001e015c3ec83c1115621d4457888b172e28d40c181930f4a122c2448615126e027202bc03700760d740518dff00ae024c2248be3076616ec51a899f074e1e9c3d68255091612241a689e515d600d40ff8c0f00ca03aa051cdff001e23f43fc889b110a24b412a87ad0f4a255c0c989370526))) (q (q (ReplayFast.packedGroup 6 0xd4430d87a713ca14ac1c7803114420ddc0d5800781fa0e3c42c815518ae28cc25681f31b0a03a40688735000e052413a401b801a002416e835d06a2186c3d38a2113ca00d41c7852b0062216407e807b008601e423688d911ba006c4484043806a01ec0068351071e00c430d87a713ca14ac3d2893706ee28840aa8c571322013a01acc7f0009006e0b480ca800b000c00d838f000a010c65f803480870034024808711b50076006835080371524002800d003a0f4470387a70f5a28844ab89cb0006018429c842903ee006c00c88c70106236200dc005001a0f4403084290a7207dc70387a71442272c3d689571b1a0c44021801b009700340314043801a205201ac00d1322381a00ec54906ba000c00683510c36006450887e50055006e1338466803311a400482dd0c3601e46af8ae90f4e0c441878019134e279439186c30c720f8c02581770e761b2408c838b013900160d5800d00f600141c78b11003a179c029807300da061c30e801b159e2614188830f0f4a11ec068814b0d4d00760028b11071e01ec0d5800d007a327456787a71442269c4f289cb0c76314c045805d01fa010c03e8a6900a2153a002c07b001a0014039861d0f4e28844e587af0eba1eb44ab89e502ca06bc4f2800d03220594223821d1ada0d0402c8ce90916122432c813b006a17ac25440058a9201ec0d5800d0bce000c01e8c9d0f4e28844d389e513960174234879b0c7207dc045800500f21b0c2198ce9013e0f8c228801d04be3202045c05d001a3634223887f0116220202ec00d10f6231c46c805d11b501e630d87a713ca11a403c863880f7002405280a300f6000c234863906be1eda03dc009014a0d74006800306a201e6234800905ba186c6af8ae90f4e07dc00c83e3011901b647a88f1000223ca02ec2bf01150036001800d0141014e46d800111b901460a580d0806b23d447e85850815009e02e8052802f099c01a400d804e000c0288017001a048c28487bd066a28445db8358802f005c013856704a5009e0018463002e01b40018017004e159c090818115da16d42b08223179101b60c08051004e354c036405980f6315a00bc01700a2354c001846300120b7403c861f00b2025454087a703ee269c21a843302b6274407c83e30682032a04ac02700a2237c46d86fb133d01e602880270eaa0d0432c84430229005e078802700f201440b2821d08e6110c30d82cb0f4a1ebc3d889370eba1a2c5dc80c3054e0d0432c8095030900460088016801f058c00740fb83f6003a07bc97f001d0256008809481e31c5c00740ef8a8a003a075c501001d039e4e9800e81cb335c00740e18fb6003a06cc263001d01be037800e81ab106c00740d1802205ba067cdd3001d032e008837a819333bc00740c1865a003a05fc9b3001d02f6008833c81770c9400740b7933a003a058cae3001d02b6498800e81570a0400740a3863a003a04bc17d001d003609187bd1422003430e4027804e028a034c8910a2a236a01dc61d0f4e27946748267197a1e6c0fb8469134e056c391800905ba0d0c6a18c47012d009e00780ab004e1c5c0288069118e224428a83410076236a034c00f00a2009c00187171aa6179c03489248157003c01380510006118c38b8d530bce02ac5674027804e028a054c189039d020e46d82670151020604081fe80c32b5c234813908da1f9444888d90106236c5d28a3b00c100be448851b11b1009e02880ef004e179c0018d53015a14a405880590ace00bc1c740b18a5201443aa83ad06822732056c46300a2354c29c80ab80d20d62054c31108cd013e00884ad0c7203f400482dd16a220946c2807d009604bc1bd873b0dda0d044eb89a11756013c27a4027804e028e00180a180a206244e84027800601442f38027014202140c080938a1a110c46680a3090e0a9c2a4832a804f118c06180930886009a051c08f0a561ef45088919035a232a050c1810059026e1c781ae812701440d588c70fca2364153808b0302236a047cc570a1a044a01fc03f0ff102364d389e5007100361df800c805b236c28688d8804f2ba400c8014801b00b430d4009801a00240138d52810702344634073830e0afc0c84027830200340048be1004e0a9c0dd405d8a222a5a024c891058221ea004c009001a01444c8403181b2186a004c00f0062120c007802706ba0034004806b00921f9c02e80028063009c006803100e6003c29e829a80e70ab40c8402780e6009c0ac800c80e7003c0068083001a009c14c8071001e06740394027804e023c007800d007a071c6a9408f801a0efc1538326811b0af44484027804e0034028806b855a037a018c031001d009e007800d0106003c0358027001a0abc00483b10f4e1eb44ab82ad1686279460988810fa221fc4f78404810700244c8406b8092003a013c1bd0019008e241800e801b009c006806b004e008c06d80c1001a033448d87a5126e0712011c02700460034035c0c101ee24ba011c02701ba179c0608003019a110c24384610c3e008c3d389d1095a1c8c150896680d3110c24384610c3e1534011405d8f4e269c02e89e100d101962b380f080bb1f9402e403f932e2162013c00d004e019401f4027801a009c1d6800300d61874284891f06e901ee2bc814480cb003c00180650ace009c00483510c3e1e9c3d789e51436) (ReplayFast.packedGroup 6 0x4001835d0112029c2f38463090e002416e80a303ca069c3db8757035e33143cd8585019603d42528701168a0e52005c747005500260008044800f000416b400581da0006004800d0002142400280070016036c0b6851d018e138c04b80b107ee0054064400b8006001c2f3800d01be043415680dd06a204140108066800f0004284800d001e002c1a8800700220f4430f87a7134e2794001846900ca18e2008c00d001e26441ae800706a2002416e861f0f4e1ebc4d389e51436332c00184690f3600443614007800e003c0e18000800f001c009800b150e002405d800f001a03ea003c35d0006003400789910bce00141a880068027002c00780050036004a005c00f000200bc006800b071e2644492400b801e00040058374802b00540b580b2802b0024002813100e1004631c843301f20062007c1810009002e63f8004800f139400f4005800a0004004800b01a6144428a80db018e02dc07b800680170014000800b004e025c1e2800d06a211cc007861f150224943d382f50ace269c05580990081002e00580050022004e0008509001a0b6c0704011801a0d4400280f7012e002c00085091bee1e9c4d389e51a6e004431e82f50156026426f4011801611cc69b400b800a004c0008009016e01a4005835d001a0b741a8861f08e61e9c3d78011134e279450d86ab0c7a18e40fb800308660f8c01c4013800a002405b8030800b004c0008005005a124400180930109004e006800500020d44016808f06ba000c1d887a71422269c4f2815b0866048c2648036800b0004066850d01a50006006800101be0374223806b0c42001406d800905ba011a002c001000a004c054800d00d6037c06e8447021a006c08380210005004e006800101be0374223810d000a0024069806b0c421eb43d28957126e004c06d8195031a06241a780b7018e064c3678407012213e2009c5e70002034c02a800280030004002800f8016003401e400b8012003405b8990800300341a880010006003c006861d0f5e286c66580150015003e00980030002003430e87af143600141a88ccb0f4e27944d384bf0bce005c02f800f0086237200bc03f118d005602f800d0c3a1ebc50d8ccb0f4e279400b8903001f00940148521173d002e00a804d0c3a1eb457587a713ca002416e800b16822b6c2dc80fd001d005600a88de801718743d389e5001a002416e890311062374026879b001632f2007ccd90195002e00780bc800300140058000802f003430e87af1436332c02f8cdb002d006e01184150a3e162c2e882230abe140c5ac893c801700240068071026202fc06781e103420b6c037800b014626242e6810101c90006002801b003a35ac000833b006900066a18d490002283201ac009001a028c05b80e7015a07e40818b1c803b152400d861d0f621a2c3d38005097e000c00e8d6d091e1234024804d0096017c5608035133e00ec37d404b8c3a35b424787ad15d61e9c4f2800d118e260443c87e119b233740078056809327944d3800d0ff2234446f841919d2010e234879b197a02bc21940359a8618dc207401d8006006c30e87a70e4627944d3800500120b741ae80b7003a11a43cd8cbd02b607dc00a8c99165a02f401c80f901e6012c21c820b133e33741a78080802b003420c8014803b237c46d87e5022a2cb44cf8cdd069e0774448800d10f618743d289370f5a255c6b186cf0f1613e425a8221017213b200dc01b0026001401a85e7000618743d389e5134e001425f84690f3632f40ad81f7007e33a400e844708660f8c0278450803b0034440801d110500fe0068d8d002900d600480f7006306940678070803b171400e401b8036004c69b401d8f5a255c51d81370169006e009800d000a03dc16d853501c10056006861d0f5e286c66587a713ca269c00482dd08d21e6c00a8acf0866116c00cc3e30179004e006861d0f5e286c00e8ccb003a0d74508802b000500463d68957001a22040628882801f111c1714005801a001406f80dd088e033400482dd0022038c55887a70f5a28841bb8aeb001e041c403801901b605cc0cb812b024e09e454d856d002500662f380050022038c06e800d01be2ac40078107100e03343d38a210cee05fc3d8868b0f5e1d7415f8447021a062c68283ab0752074c0ff873d05ee16da007c00501ba003406f801101c62ac400780db0f621a2c3d7875d057e111c086818b03122b046448d0503fe19641b4823d0bda0e62009c14908050046006800501be0374223861b0f4a002405181da801f179c2a48005001a037c06e8447036a04b2003c0e3026a2682002c00d06a2186c3d389e50022006c65782f5000a002407d8009002200341a8861b0f4e0ddc00d800711b2237400788de800f00341a880070023001400d800d06a2152400180190092236400988de800f186c3d389e5013500160d5800d06a2186c3d389e5003601ec002852b000e04e42348302800f00341a8861b0f4e2794295801b195e28841bb8006800b003403d803d0356006c00283510c361e9c510803f09ca1524001801911b2004446f401b801a006c01a838f06a2186c01887a71442279442c852b01fa010c236813908d20c3c46e804f804a03a2021c01b001a010c1e88035071e0d44018861b0f4e27942958a210f4a24dc1bb8155009e315a021c035001a)) (q (ReplayFast.packedGroup 3 0x1c406c80eb0299001e0018001001a0014003808900220b64243811703c90046000800303ca00242638005002232f43db80a3034d00460068005001e00042b385790a15003e006800100fd003600580010549002e000800b001a13cc5e7400d800200140f28473001e004400681af0f7a1d1c219839301de01c2008c00f0016147c02d825306a2167c060400f800a000400681e5000611a40058c7f05660dcc06b848715da098412f8a2f0b92171c1e48b4500650036000807718fe002e00082250002000c25d800d00060004002800706ba07942348535150e03545fc80c107260d440058432801b00041128005000e) (ReplayFast.packedGroup 1 0x30016000403a4003801a003c000800500220b6400982d1047e0024003800300e2033c0f081e5034204a41828247157d004e00480a3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h105 h107 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3935,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1099 70),(R u7 Z1968 7),Z2896⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4026,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2377 u106 106) u109 109) u112 112),Z3328⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,(R (R Z2642 u113 113) u123 123),Z3572⟩,⟨Z892,Z1636,Z2768,Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3958 u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),Z2011,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z428,Z4049,Z428,Z428⟩,(R u27 Z1379 27),(R (R u48 Z2456 48) u64 64),Z3382⟩,⟨(R u71 Z714 71),Z1510,Z2675,Z3619⟩,⟨Z937,(R u100 Z1731 100),Z2792,Z3841⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3980,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1184,Z2223,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z4086,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1395,Z2545,Z3439⟩,⟨Z777,(R u63 (R u27 Z1541 27) 63),Z2691,Z3696⟩,⟨Z998,(R u100 Z1851 100),(R u63 Z2814 63),Z3878⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4004,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2330 48),Z3301⟩,⟨⟨Z596,(R Z4120 u106 106),Z596,Z596⟩,Z1440,(R (R Z2592 u113 113) u122 122),Z3508⟩,⟨Z847,Z1593,(R (R Z2748 u113 113) u125 125),Z3764⟩,⟨Z1048,(R u6 Z1923 6),(R Z2856 u127 127),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1110,(R u7 Z1977 7),Z2906⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4030,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u27 Z1333 27),(R u63 (R u48 Z2390 48) 63),Z3337⟩,⟨⟨(R u70 Z674 70),Z4162,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1492,Z2647,Z3579⟩,⟨Z897,(R u1 Z1644 1),Z2777,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),(R u100 Z2038 100),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z437,Z4056,Z437,Z437⟩,(R u27 Z1383 27),(R (R u48 Z2461 48) u64 64),Z3388⟩,⟨(R u71 Z726 71),Z1514,(R u100 Z2679 100),Z3635⟩,⟨(R Z950 u91 91),(R u107 (R u100 Z1777 100) 107),Z2797,Z3860⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3984,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1194,(R u48 Z2242 48),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z552,(R Z4093 u109 109),Z552,Z552⟩,Z1415,Z2553,Z3446⟩,⟨(R u1 Z798 1),(R u63 Z1549 63),Z2700,Z3712⟩,⟨Z1002,Z1869,(R u63 Z2821 63),Z3897⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4008,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1275,Z2335,(R (R Z3311 u112 112) u127 127)⟩,⟨⟨Z609,(R Z4135 u109 109),Z609,Z609⟩,(R Z1454 u61 61),Z2601,Z3515⟩,⟨Z858,(R Z1612 u64 64),Z2754,Z3778⟩,⟨(R u6 Z1065 6),(R u70 Z1938 70),Z2860,(R Z3921 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2910⟩,⟨⟨(R u1 Z370 1),(R Z4037 u106 106),(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u27 Z1345 27) u59 59),(R (R (R Z2432 u109 109) u112 112) u127 127),Z3352⟩,⟨(R u7 Z694 7),Z1497,Z2652,Z3598⟩,⟨Z905,(R u1 Z1656 1),Z2783,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3970,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1163,Z2130,(R Z3103 u123 123)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,Z1387,(R u57 Z2497 57),Z3417⟩,⟨Z735,Z1520,(R u100 Z2683 100),Z3645⟩,⟨Z972,(R u100 Z1827 100),Z2803,Z3864⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3990,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1212,(R u100 Z2269 100),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z564,Z4098,Z564,Z564⟩,Z1419,(R Z2565 u58 58),Z3483⟩,⟨(R u1 Z806 1),Z1562,Z2713,Z3735⟩,⟨Z1019,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2833,Z3903⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4012,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1292 u58 58),(R u48 Z2340 48),Z3317⟩,⟨⟨(R u6 Z638 6),Z4147,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),(R Z2615 u59 59),Z3546⟩,⟨Z868,Z1623,Z2759,Z3784⟩,⟨(R u6 Z1073 6),(R u70 Z1946 70),(R Z2881 u64 64),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3952,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z3052⟩,⟨⟨(R Z391 u41 41),Z4043,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1375,(R u48 Z2440 48),Z3375⟩,⟨(R u7 Z701 7),Z1505,Z2660,Z3614⟩,⟨Z921,Z1701,Z2787,Z3835⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3974,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1174,(R (R Z2142 u41 41) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u27 Z477 27),(R Z4081 u109 109),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1391,(R u57 Z2505 57),Z3427⟩,⟨(R u48 Z755 48),Z1526,(R u100 Z2687 100),Z3668⟩,⟨Z977,(R u100 Z1847 100),(R u63 Z2808 63),Z3874⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3998 u109 109),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),(R Z2300 u61 61),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z578,(R Z4116 u106 106),Z578,Z578⟩,(R Z1425 u91 91),(R (R Z2588 u113 113) u122 122),Z3495⟩,⟨(R u65 Z824 65),(R (R Z1585 u91 91) u127 127),(R Z2726 u61 61),Z3759⟩,⟨Z1035,(R u6 Z1915 6),Z2844,Z3907⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4019,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1307,(R u48 Z2345 48),Z3321⟩,⟨⟨(R u6 Z650 6),Z4151,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1483,(R Z2619 u59 59),Z3564⟩,⟨Z880,Z1631,Z2764,Z3792⟩,⟨(R u70 Z1086 70),(R u70 Z1951 70),(R Z2885 u64 64),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3936,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),(R u7 Z1973 7),Z2899⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4027,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1321 u122 122),(R (R (R Z2378 u106 106) u109 109) u112 112),Z3331⟩,⟨⟨(R u70 Z667 70),Z4158,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,(R Z2643 u113 113),Z3574⟩,⟨Z894,Z1637,Z2770,Z3817⟩⟩,⟨⟨⟨Z88,(R Z3961 u109 109),Z88,Z88⟩,(R u71 Z1148 71),(R u48 Z2019 48),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z431,Z4050,Z431,Z431⟩,(R u27 Z1380 27),(R (R u48 Z2458 48) u64 64),Z3384⟩,⟨(R u71 Z717 71),Z1511,(R u100 Z2676 100),Z3620⟩,⟨(R Z945 u91 91),(R (R Z1744 u97 97) u106 106),Z2793,Z3854⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3981,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1186,(R u48 Z2235 48),Z3198⟩,⟨⟨Z527,Z4087,Z527,Z527⟩,Z1412,Z2547,Z3441⟩,⟨(R Z787 u112 112),(R u63 Z1543 63),(R u100 Z2692 100),Z3707⟩,⟨Z999,Z1852,(R u63 Z2815 63),Z3879⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4005,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1234 57),(R u48 Z2332 48),Z3303⟩,⟨⟨Z599,(R Z4121 u106 106),Z599,Z599⟩,(R Z1450 u61 61),(R Z2593 u122 122),Z3509⟩,⟨Z849,Z1595,(R (R Z2751 u113 113) u125 125),Z3773⟩,⟨(R Z1051 u69 69),(R u6 Z1924 6),(R Z2857 u127 127),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1116 7),(R u7 Z1978 7),Z2907⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4032,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u27 Z1336 27),(R u63 (R u48 Z2392 48) 63),Z3339⟩,⟨⟨(R u70 Z676 70),Z4163,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1493,Z2648,Z3589⟩,⟨Z898,(R u1 Z1647 1),Z2780,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),(R u100 Z2043 100),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,(R u27 Z1384 27),(R u57 Z2490 57),Z3390⟩,⟨(R u71 Z727 71),Z1516,Z2680,Z3639⟩,⟨Z951,(R u100 Z1778 100),Z2800,Z3861⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3987,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1200,(R u107 (R u100 Z2257 100) 107),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z553,Z4095,Z553,Z553⟩,Z1416,Z2560,Z3469⟩,⟨(R u1 Z800 1),(R u63 Z1550 63),Z2701,Z3713⟩,⟨Z1003,(R Z1874 u5 5),(R u63 Z2823 63),Z3900⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4009,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1277,Z2336,(R (R Z3313 u112 112) u127 127)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z4136 u109 109),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R (R Z1476 u89 89) u125 125),Z2607,Z3519⟩,⟨Z860,(R Z1613 u64 64),Z2755,Z3780⟩,⟨(R u6 Z1067 6),(R u70 Z1940 70),Z2862,(R Z3922 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3947,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1126 7),(R u71 Z1994 71),Z2911⟩,⟨⟨(R u1 Z373 1),(R Z4039 u109 109),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u27 Z1346 27) u59 59),(R u48 Z2436 48),Z3353⟩,⟨(R u7 Z695 7),Z1499,Z2654,Z3602⟩,⟨(R u27 Z907 27),Z1693,Z2784,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3971,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1168,(R (R Z2138 u41 41) u58 58),(R Z3104 u122 122)⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z4061,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,Z1388,(R u57 Z2499 57),Z3422⟩,⟨Z739,Z1522,Z2684,Z3651⟩,⟨Z973,(R u100 Z1829 100),Z2804,Z3866⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3993 u106 106),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1213,Z2278,(R Z3210 u122 122)⟩,⟨⟨Z574,Z4099,Z574,Z574⟩,Z1420,(R Z2567 u58 58),Z3488⟩,⟨(R u1 Z811 1),Z1563,(R Z2721 u61 61),Z3737⟩,⟨Z1022,Z1905,Z2835,Z3904⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4015,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1293 u58 58),(R u48 Z2341 48),Z3318⟩,⟨⟨(R u6 Z641 6),Z4148,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1480 u89 89) u125 125),(R Z2616 u59 59),Z3547⟩,⟨Z873,Z1626,Z2760,Z3786⟩,⟨(R u6 Z1074 6),(R u70 Z1947 70),Z2882,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3953,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z421,Z4044,Z421,Z421⟩,(R u27 Z1376 27),(R u48 Z2442 48),Z3376⟩,⟨(R u7 Z703 7),Z1506,Z2662,Z3615⟩,⟨Z925,Z1710,Z2788,Z3837⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3975,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1176,(R Z2143 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u27 Z480 27),Z4083,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1392,(R u57 Z2506 57),Z3433⟩,⟨(R u48 Z758 48),Z1534,Z2688,Z3670⟩,⟨Z979,(R u100 Z1848 100),(R u63 Z2811 63),Z3875⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4001,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),(R (R Z2301 u41 41) u61 61),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z579,(R Z4117 u106 106),Z579,Z579⟩,(R Z1426 u91 91),(R (R Z2589 u113 113) u122 122),Z3498⟩,⟨(R u65 Z830 65),(R (R Z1586 u91 91) u127 127),Z2729,Z3760⟩,⟨Z1039,(R u6 Z1918 6),Z2845,Z3908⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4021 u106 106),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1317 u89 89) u122 122),Z2346,Z3323⟩,⟨⟨(R u6 Z651 6),Z4153,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1484,(R Z2620 u59 59),Z3566⟩,⟨Z884,Z1633,Z2765,Z3801⟩,⟨(R u70 Z1089 70),Z1958,Z2887,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3940,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1102 70),(R u7 Z1974 7),Z2900⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4028,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u27 Z1327 27),Z2382,Z3333⟩,⟨⟨(R u70 Z668 70),Z4159,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,(R (R Z2644 u113 113) u123 123),Z3575⟩,⟨Z895,Z1638,Z2771,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3962 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1150 71),(R u48 Z2025 48),Z3095⟩,⟨⟨Z433,(R Z4052 u106 106),Z433,Z433⟩,(R u27 Z1381 27),(R (R u48 Z2459 48) u64 64),Z3385⟩,⟨(R u71 Z720 71),Z1512,Z2677,Z3632⟩,⟨(R Z948 u91 91),Z1746,Z2794,Z3858⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3982,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1187,(R u48 Z2236 48),Z3199⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,Z1413,Z2548,Z3443⟩,⟨Z792,(R u63 Z1544 63),(R u100 Z2693 100),Z3708⟩,⟨Z1000,Z1860,(R u63 Z2817 63),Z3881⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4006,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1269,(R u48 Z2333 48),Z3305⟩,⟨⟨(R Z601 u5 5),(R Z4133 u109 109),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1451 u61 61),Z2594,Z3510⟩,⟨Z854,(R Z1609 u64 64),(R (R Z2752 u113 113) u125 125),Z3775⟩,⟨(R Z1053 u69 69),(R u6 Z1925 6),(R Z2858 u127 127),(R Z3917 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z2908⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4034,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u27 Z1339 27),(R u63 Z2396 63),Z3341⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1494,Z2649,Z3591⟩,⟨(R u27 Z900 27),(R u1 Z1650 1),Z2781,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1156 71),(R u100 Z2049 100),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z442,Z4058,Z442,Z442⟩,(R u27 Z1385 27),(R u57 Z2493 57),Z3410⟩,⟨(R u71 Z729 71),Z1518,(R u100 Z2681 100),Z3641⟩,⟨Z952,(R u107 (R u100 Z1780 100) 107),Z2801,Z3862⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3988,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1207,(R u107 (R u100 Z2258 100) 107),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,Z1417,(R Z2562 u58 58),Z3470⟩,⟨(R u1 Z802 1),(R u63 (R u27 Z1552 27) 63),Z2703,Z3715⟩,⟨Z1004,(R Z1875 u5 5),(R u63 Z2824 63),Z3901⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4010,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1286,Z2337,(R (R Z3314 u112 112) u127 127)⟩,⟨⟨Z633,(R Z4137 u109 109),Z633,Z633⟩,(R (R Z1477 u89 89) u125 125),Z2610,Z3524⟩,⟨Z863,Z1620,Z2757,Z3782⟩,⟨(R u6 Z1069 6),(R u70 Z1941 70),Z2869,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3948,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R u71 Z1997 71),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z376 1),Z4041,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u27 Z1347 27) u59 59),(R u48 Z2437 48),Z3372⟩,⟨(R u7 Z697 7),Z1500,Z2656,Z3603⟩,⟨(R u27 Z913 27),Z1698,Z2785,Z3832⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z1170,(R (R Z2140 u41 41) u58 58),Z3158⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z4077,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1389,(R u57 Z2502 57),Z3424⟩,⟨(R u48 Z746 48),Z1523,(R u100 Z2685 100),Z3661⟩,⟨Z975,(R u100 Z1838 100),Z2806,Z3868⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3994 u106 106),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2297 u41 41) u61 61),(R u63 Z3231 63)⟩,⟨⟨Z575,Z4100,Z575,Z575⟩,Z1421,Z2583,Z3489⟩,⟨Z814,(R (R Z1582 u91 91) u127 127),(R Z2722 u61 61),Z3756⟩,⟨(R Z1025 u5 5),(R u6 Z1912 6),Z2838,Z3905⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4016,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1294 u58 58),(R u48 Z2342 48),Z3319⟩,⟨⟨(R u6 Z647 6),Z4149,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2617,Z3550⟩,⟨Z875,Z1628,Z2761,Z3787⟩,⟨(R u6 Z1076 6),(R u70 Z1949 70),(R Z2883 u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3954,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1142 71),(R u71 Z2004 71),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z424,Z4045,Z424,Z424⟩,(R u27 Z1377 27),(R u48 Z2444 48),Z3378⟩,⟨(R u7 Z704 7),Z1508,Z2665,Z3616⟩,⟨Z928,(R Z1715 u36 36),Z2790,Z3839⟩⟩,⟨⟨⟨Z188,Z3976,Z188,Z188⟩,Z1178,(R u107 (R u105 Z2198 105) 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z496 u43 43),Z4084,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1393,Z2511,Z3434⟩,⟨Z760,(R u27 Z1535 27),(R u100 Z2689 100),Z3689⟩,⟨Z985,(R u100 Z1849 100),Z2812,Z3876⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4002,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2302 u41 41) u61 61),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z580,(R Z4118 u106 106),Z580,Z580⟩,Z1428,(R Z2590 u113 113),Z3500⟩,⟨(R (R Z840 u89 89) u113 113),Z1587,Z2730,Z3762⟩,⟨Z1041,(R u6 Z1920 6),(R Z2853 u127 127),Z3911⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4023 u109 109),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1318 u89 89) u122 122),Z2348,Z3326⟩,⟨⟨(R u6 Z653 6),Z4154,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1485,Z2627,Z3569⟩,⟨Z886,Z1634,Z2766,Z3803⟩,⟨(R u70 Z1093 70),(R u7 Z1965 7),Z2889,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3941,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),(R u7 Z1976 7),Z2903⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4029,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u27 Z1328 27),(R u63 (R u48 Z2385 48) 63),Z3335⟩,⟨⟨(R u70 Z670 70),Z4160,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,(R (R Z2646 u113 113) u123 123),Z3577⟩,⟨Z896,Z1639,Z2776,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3965,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1152 71),(R Z2034 u36 36),Z3097⟩,⟨⟨Z434,(R Z4054 u109 109),Z434,Z434⟩,(R u27 Z1382 27),(R (R u48 Z2460 48) u64 64),Z3386⟩,⟨(R u71 Z723 71),Z1513,Z2678,Z3633⟩,⟨(R Z949 u91 91),(R (R Z1768 u36 36) u43 43),Z2796,Z3859⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3983,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1189,Z2239,Z3204⟩,⟨⟨Z551,(R Z4091 u106 106),Z551,Z551⟩,Z1414,Z2551,Z3445⟩,⟨(R u1 Z795 1),(R u63 (R u27 Z1547 27) 63),Z2695,Z3710⟩,⟨Z1001,Z1866,(R u63 Z2820 63),Z3896⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4007,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1274,Z2334,Z3308⟩,⟨⟨(R Z602 u5 5),(R Z4134 u109 109),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1453 u61 61),Z2595,Z3512⟩,⟨Z856,(R Z1610 u64 64),Z2753,Z3776⟩,⟨(R u6 Z1063 6),(R u70 Z1935 70),Z2859,(R Z3918 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3945,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z2909⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4035,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u27 Z1344 27) u59 59),(R u63 Z2398 63),Z3351⟩,⟨(R u70 Z679 70),Z1496,Z2651,Z3596⟩,⟨Z902,(R u1 Z1653 1),Z2782,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3969,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1158,(R Z2061 u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z443,Z4059,Z443,Z443⟩,Z1386,(R u57 Z2496 57),Z3412⟩,⟨(R u71 Z732 71),Z1519,Z2682,Z3644⟩,⟨Z963,(R u107 Z1789 107),Z2802,Z3863⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3989,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1210,(R u107 Z2259 107),(R Z3208 u125 125)⟩,⟨⟨Z555,Z4097,Z555,Z555⟩,Z1418,(R Z2563 u58 58),Z3472⟩,⟨(R u1 Z804 1),(R u63 (R u27 Z1553 27) 63),Z2712,Z3733⟩,⟨Z1013,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2829,Z3902⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4011,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1291 u58 58),Z2339,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u6 Z635 6),(R Z4138 u109 109),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),Z2613,Z3545⟩,⟨Z866,Z1622,Z2758,Z3783⟩,⟨(R u6 Z1071 6),(R u70 Z1944 70),(R Z2880 u64 64),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3951,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R u71 Z1999 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z379 1),Z4042,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u27 Z1348 27) u59 59),(R u48 Z2439 48),Z3373⟩,⟨(R u7 Z700 7),Z1502,Z2658,Z3613⟩,⟨(R u27 Z916 27),Z1699,Z2786,Z3833⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3973,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1172,(R (R Z2141 u41 41) u58 58),Z3178⟩,⟨⟨Z474,(R Z4079 u106 106),Z474,Z474⟩,Z1390,(R u57 Z2503 57),Z3425⟩,⟨(R u48 Z752 48),Z1525,Z2686,Z3663⟩,⟨Z976,(R u100 Z1846 100),Z2807,Z3873⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3997 u109 109),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1223 57),(R (R Z2299 u41 41) u61 61),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z577,(R (R Z4114 u106 106) u109 109),Z577,Z577⟩,(R Z1422 u91 91),Z2586,Z3491⟩,⟨(R u65 Z821 65),(R (R Z1583 u91 91) u127 127),(R Z2725 u61 61),Z3758⟩,⟨(R Z1027 u5 5),(R u6 Z1914 6),Z2839,Z3906⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4018,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1295 u58 58),(R u48 Z2343 48),Z3320⟩,⟨⟨(R u6 Z648 6),Z4150,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1482,(R Z2618 u59 59),Z3563⟩,⟨Z876,Z1629,Z2762,Z3789⟩,⟨(R u6 Z1077 6),(R u70 Z1950 70),(R Z2884 u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3957 u106 106),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),Z2005,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z425,Z4046,Z425,Z425⟩,(R u27 Z1378 27),(R u48 Z2448 48),Z3380⟩,⟨(R u7 Z706 7),Z1509,Z2674,Z3617⟩,⟨Z931,(R Z1716 u36 36),Z2791,Z3840⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3979,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1181,(R (R u107 Z2221 107) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u107 Z507 107),Z4085,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1394,Z2541,Z3437⟩,⟨Z771,(R u63 Z1538 63),(R u100 Z2690 100),Z3690⟩,⟨Z991,(R u100 Z1850 100),Z2813,Z3877⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4003,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 (R u27 Z1231 27) 57),Z2329,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨Z590,(R Z4119 u106 106),Z590,Z590⟩,Z1439,(R (R Z2591 u113 113) u122 122),Z3501⟩,⟨Z845,Z1589,(R (R Z2747 u113 113) u125 125),Z3763⟩,⟨Z1045,(R u6 Z1921 6),(R Z2854 u127 127),Z3912⟩⟩,⟨⟨⟨Z315,Z4025,Z315,Z315⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2376 u106 106) u109 109) u112 112),Z3327⟩,⟨⟨(R u70 Z661 70),Z4155,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,(R (R Z2641 u113 113) u123 123),Z3570⟩,⟨Z889,Z1635,Z2767,Z3805⟩,⟨(R u70 Z1095 70),(R u7 Z1967 7),Z2894,Z3934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
