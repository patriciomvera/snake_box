import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 126458467762266) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15637979273) (lf 131407143297191)) (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 14027448525) (lf 62129856897103)) (node (node (lf 7895918115861830975622) (lf 14630469637) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 94905178124558541550600218) (lf 136903762043093) (lf 208915598770236)) (node (node (lf 6375596059) (lf 16643981329) (lf 6375596059) (lf 6375596059)) (lf 175926021586976) (lf 140202699612319) (lf 3522835))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 17046683760) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13893198019) (lf 66527500738601)) (node (node (lf 3422773267) (lf 3424627) (lf 3422773267) (lf 3422773267)) (lf 3691405347) (lf 14295916691) (lf 1144045712428351662)) (node (node (lf 7969822186296669536392) (lf 1105937) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 122610379350227) (lf 14093884496544365527102)) (node (node (lf 2214846489) (lf 138548666662936) (lf 2214846489) (lf 2214846489)) (lf 13624729795) (lf 6778806339) (lf 3522841))) (node (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094009387) (lf 14832771277) (lf 15906660555)) (node (node (lf 10268876947) (lf 3309947) (lf 10268876947) (lf 10268876947)) (lf 30239992635415) (lf 121510330785941) (lf 679987)) (node (node (lf 102815008776339) (lf 15301640199) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 121510733455517) (lf 3195139)) (node (node (lf 87650737709102135901454371) (lf 119858981978166) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 117111747289283) (lf 13134568226422340206660) (lf 3375401))) (node (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (lf 15906218149) (lf 7449862223) (lf 68727060930637)) (node (node (lf 47832446984211) (lf 1089543) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 1540282755446358038) (lf 140754200232120)) (node (node (lf 12684861595) (lf 12214255633) (lf 12684861595) (lf 12684861595)) (lf 140200551866551) (lf 8523604055) (lf 3227913)) (node (node (lf 56628540153895) (lf 117661971955796) (lf 56628540153895) (lf 56628540153895)) (lf 15503843527) (lf 1062975421309026468) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331929636) (lf 139652607492186) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1044953874094915720) (lf 1044962122311188646)) (node (node (lf 663569) (lf 3244399) (lf 663569) (lf 663569)) (lf 16040583343) (lf 6107603027) (lf 69826438291535)) (node (node (lf 1253401) (lf 15435874309) (lf 1253401) (lf 1253401)) (lf 103916399583387) (lf 136903762043033) (lf 139104127525053)) (node (node (lf 10805829783) (lf 17046683665) (lf 10805829783) (lf 10805829783)) (lf 5033730115) (lf 1004422578034032798) (lf 3277077))) (node (node (node (lf 73735) (lf 3178833) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 1679437) (lf 128108608659625)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (lf 12685090981) (lf 14698569923) (lf 62129856716849)) (node (node (lf 32437539397651) (lf 11274616839) (lf 32437539397651) (lf 32437539397651)) (lf 12685107373) (lf 121510733439131) (lf 140203773386943)) (node (node (lf 270365) (lf 116559507521576) (lf 270365) (lf 270365)) (lf 15235375299) (lf 13060754226330580041762) (lf 3277083))) (node (node (node (lf 368645) (lf 3490135) (lf 368645) (lf 368645)) (lf 4094009381) (lf 15906611405) (lf 16040878251)) (node (node (lf 14295408787) (lf 3441021) (lf 14295408787) (lf 14295408787)) (lf 1396149973036613654) (lf 121510330671253) (lf 2039929)) (node (node (lf 837756402579759250) (lf 917511) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523341871) (lf 139103053717661) (lf 3285391)) (node (node (lf 55528357437477) (lf 136351656640566) (lf 55528357437477) (lf 55528357437477)) (lf 15369609413) (lf 13134568226422339960868) (lf 3522857))) (node (node (node (lf 647215) (lf 3539297) (lf 647215) (lf 647215)) (lf 3288719403) (lf 16040730831) (lf 13429734148748914294828)) (node (node (lf 84023517546408279781031942) (lf 10200743941) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711622825) (lf 119311441748119) (lf 8523849851)) (node (node (lf 14832378013) (lf 14227767313) (lf 14832378013) (lf 14832378013)) (lf 140200551833759) (lf 52232909938767) (lf 3195149)) (node (node (lf 56628540203047) (lf 14227996756) (lf 56628540203047) (lf 56628540203047)) (lf 127008023044291) (lf 56631493189671) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 138553766936676) (lf 101716168335525) (lf 101716168335525)) (lf 1486230763086635074) (lf 62129454243941)) (node (node (lf 1712273) (lf 3408241) (lf 1712273) (lf 1712273)) (lf 7583703087) (lf 5839151171) (lf 13503584176538181550126)) (node (node (lf 1261021641035644936) (lf 16643981317) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855787295844155546) (lf 16711884953) (lf 139104060407996)) (node (node (lf 12819095707) (lf 102264782405656) (lf 12819095707) (lf 12819095707)) (lf 5570617411) (lf 6376005665) (lf 3227927))) (node (node (node (lf 1122439) (lf 3195219) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 5436448837) (lf 16712016101)) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (lf 12617973924) (lf 186922681647172) (lf 13577312605488510992432)) (node (node (lf 50031738707987) (lf 12482723847) (lf 50031738707987) (lf 50031738707987)) (lf 139100906021021) (lf 120410684874907) (lf 1153061708313116862)) (node (node (lf 88521156264080) (lf 126455112319016) (lf 88521156264080) (lf 88521156264080)) (lf 55530505150531) (lf 1892579) (lf 3195173))) (node (node (node (lf 9887797121271134814212) (lf 3440987) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 5436465223) (lf 130857723248810)) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465954168998) (lf 990909030104334484) (lf 25233924200)) (node (node (lf 1286173) (lf 16912449543) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 1135028616763637916) (lf 3416479)) (node (node (lf 15369314469) (lf 117660227125306) (lf 15369314469) (lf 15369314469)) (lf 1630279) (lf 125909316706469) (lf 3391789))) (node (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 14966972615) (lf 15906676909)) (node (node (lf 100615985504407) (lf 12214255621) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 122609976533143) (lf 8523833403)) (node (node (lf 8117414157133615939732) (lf 14630469649) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1144019321196232862) (lf 69825364451359) (lf 3326221)) (node (node (lf 100617059377319) (lf 119861129461846) (lf 100617059377319) (lf 100617059377319)) (lf 15637995717) (lf 108202919607636519910162470) (lf 3195197)))) (node (node (node (node (lf 172037) (lf 3211591) (lf 172037) (lf 172037)) (node (lf 101716168319113) (lf 138553901154406) (lf 101716168319113) (lf 101716168319113)) (lf 120410282221763) (lf 62129454243881)) (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 102157552558725185994768402) (lf 17114718415)) (node (node (lf 101715094462601) (lf 17046683653) (lf 101715094462601) (lf 101715094462601)) (lf 4094124077) (lf 12765696389844703002698) (lf 1720444884832075838)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 13356277955) (lf 193520355377184) (lf 3408153))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (lf 102266259734699) (lf 13758980293) (lf 1117020816129425576)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (lf 103366442385556) (lf 186922681532436) (lf 1007699)) (node (node (lf 120407194837147) (lf 14362001415) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 990912328639266970) (lf 17249059064)) (node (node (lf 2886000675) (lf 139649252048936) (lf 2886000675) (lf 2886000675)) (lf 11953940561512599404548) (lf 59930162520133) (lf 3211559))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 6375989323) (lf 1941613)) (node (node (lf 30238650343447) (lf 3473791) (lf 30238650343447) (lf 30238650343447)) (lf 104465886920854) (lf 52232641470487) (lf 141303956054201)) (node (node (lf 2214830101) (lf 10200743953) (lf 2214830101) (lf 2214830101)) (lf 69823216672799) (lf 6376087631) (lf 3547567)) (node (node (lf 30239321546787) (lf 12483166266) (lf 30239321546787) (lf 30239321546787)) (lf 12027736546106338197510) (lf 130307497435301) (lf 3309873))) (node (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 1712209) (lf 139104127590573)) (node (node (lf 118208171532435) (lf 14227767301) (lf 118208171532435) (lf 118208171532435)) (lf 67624193450027) (lf 972895731106496662) (lf 208915598884972)) (node (node (lf 4228128799) (lf 15435874321) (lf 4228128799) (lf 4228128799)) (lf 4094042145) (lf 122610245099727) (lf 3260687)) (node (node (lf 819750800968704134) (lf 136353804124246) (lf 819750800968704134) (lf 819750800968704134)) (lf 15637995657) (lf 131407277777123) (lf 3309887))))) (node (node (node (node (node (lf 548883) (lf 3473729) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 14630649946) (lf 1384489) (lf 1384489)) (lf 1044953874766020804) (lf 1071984270166999238)) (node (node (lf 139273) (lf 3309933) (lf 139273) (lf 139273)) (lf 16040452267) (lf 114912791199888) (lf 62129856897071)) (node (node (lf 7896026202252887867526) (lf 14630821978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 94905178124557991190806554) (lf 119311441764505) (lf 141304224653533)) (node (node (lf 4228112407) (lf 16644186232) (lf 4228112407) (lf 4228112407)) (lf 175925887369248) (lf 140202699579599) (lf 3178773))) (node (node (node (lf 1351813) (lf 3244363) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14698537163) (lf 66528037642281)) (node (node (lf 5570256915) (lf 3473779) (lf 5570256915) (lf 5570256915)) (lf 3691405331) (lf 14698602707) (lf 62129856946257)) (node (node (lf 7969822190145161576584) (lf 1187975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107757) (lf 122610379350219) (lf 141304358887647)) (node (node (lf 270367) (lf 139648178307096) (lf 270367) (lf 270367)) (lf 14161600707) (lf 6778806307) (lf 3162395))) (node (node (node (lf 237585) (lf 3408215) (lf 237585) (lf 237585)) (lf 3288703013) (lf 15906513101) (lf 15906660523)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973036711974) (lf 117112149942421) (lf 1666398938913718322)) (node (node (lf 120407194820755) (lf 15301927012) (lf 120407194820755) (lf 120407194820755)) (lf 4228309039) (lf 139103053766861) (lf 3219847)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 125907840311491) (lf 13134568226422340206628) (lf 3408169))) (node (node (node (lf 385041) (lf 3473761) (lf 385041) (lf 385041)) (lf 15906349229) (lf 14027448523) (lf 68727060930605)) (node (node (lf 47832447049751) (lf 1187845) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297257) (lf 1540278906820018198) (lf 136904768684216)) (node (node (lf 14832345243) (lf 12215001142) (lf 14832345243) (lf 14832345243)) (lf 140200551866543) (lf 6376054815) (lf 3293449)) (node (node (lf 30239724199971) (lf 119860995244116) (lf 30239724199971) (lf 30239724199971)) (lf 15503909063) (lf 1062977070777794724) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3391811) (lf 1597573) (lf 1597573)) (node (lf 10920940888539839889416) (lf 126459138850916) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1044953874766020744) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 5704933443) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 15436128358) (lf 18143619768341) (lf 18143619768341)) (lf 105015911211163) (lf 16711885013) (lf 140754468831452)) (node (node (lf 12819112095) (lf 17046839422) (lf 12819112095) (lf 12819112095)) (lf 5570601027) (lf 1144036915530088606) (lf 3326229))) (node (node (node (lf 188423) (lf 3211601) (lf 188423) (lf 188423)) (lf 1400875) (lf 5436448843) (lf 16712016103)) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (lf 12685090965) (lf 14698569875) (lf 62129722695761)) (node (node (lf 50031738724379) (lf 11275395112) (lf 50031738724379) (lf 50031738724379)) (lf 12685107357) (lf 121510733373595) (lf 140754603065566)) (node (node (lf 270361) (lf 117659019165736) (lf 270361) (lf 270361)) (lf 8338874188302428700867) (lf 15504023779) (lf 3326235))) (node (node (node (lf 368669) (lf 3539287) (lf 368669) (lf 368669)) (lf 7315234853) (lf 8707854109071898132676) (lf 16040681643)) (node (node (lf 10537345173) (lf 3473789) (lf 10537345173) (lf 10537345173)) (lf 105015777091751) (lf 990910679573217476) (lf 25233924200)) (node (node (lf 981871590655615122) (lf 1106032) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341855) (lf 1135028616763703500) (lf 3293443)) (node (node (lf 10773096719422698307588) (lf 138550679928886) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 15369674949) (lf 130307766132963) (lf 3244331))) (node (node (node (lf 9961593105864873607174) (lf 3309923) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 13893198023) (lf 13429788193594314162220)) (node (node (lf 87421443301523) (lf 10201636888) (lf 87421443301523) (lf 87421443301523)) (lf 16711622809) (lf 122610110881943) (lf 8389615707)) (node (node (lf 12684861589) (lf 14228267092) (lf 12684861589) (lf 12684861589)) (lf 860289795624386718) (lf 69825364451415) (lf 3244301)) (node (node (lf 88858040197222780681601030) (lf 136353669906516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127008023109831) (lf 61029808136231) (lf 3440955)))) (node (node (node (node (lf 106662426886276) (lf 3227973) (lf 106662426886276) (lf 106662426886276)) (node (lf 92919941079177) (lf 139653278580836) (lf 92919941079177) (lf 92919941079177)) (lf 1486237360290627659) (lf 66527500755045)) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (lf 3288703017) (lf 5839151123) (lf 17114718439)) (node (node (lf 1261025489527685128) (lf 16644087928) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 103366643761306) (lf 1117012018962530456) (lf 2089087)) (node (node (lf 14966579355) (lf 116558433779736) (lf 14966579355) (lf 14966579355)) (lf 6644359235) (lf 23623090256) (lf 3277079))) (node (node (node (lf 1237127) (lf 3342675) (lf 1237127) (lf 1237127)) (lf 11745468587) (lf 7315529805) (lf 136904835899561)) (node (node (lf 945840594210685075) (lf 3473785) (lf 945840594210685075) (lf 945840594210685075)) (lf 12617973908) (lf 186922681647124) (lf 13577312605488242360368)) (node (node (lf 10404224882845128286226) (lf 12483354682) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980091053) (lf 999920078253867210) (lf 140203706269886)) (node (node (lf 2617548835) (lf 11275206696) (lf 2617548835) (lf 2617548835)) (lf 55531042021443) (lf 15504007363) (lf 3227941))) (node (node (node (lf 1286289) (lf 3490139) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 6376005711) (lf 130857723052202)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 990910679573102740) (lf 25233924200)) (node (node (lf 2214830107) (lf 16912539772) (lf 2214830107) (lf 2214830107)) (lf 69823216705583) (lf 1135028616360984732) (lf 3449251)) (node (node (lf 15369347237) (lf 119859250413626) (lf 15369347237) (lf 15369347237)) (lf 56630687883331) (lf 130307766132933) (lf 3457327))) (node (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 16040714439) (lf 16980484301)) (node (node (lf 118208171548823) (lf 12214902838) (lf 118208171548823) (lf 118208171548823)) (lf 34638710399003) (lf 999917878962176198) (lf 8255135803)) (node (node (lf 1302559) (lf 14630920282) (lf 1302559) (lf 1302559)) (lf 1144019320927797406) (lf 69825364418639) (lf 3162383)) (node (node (lf 127005338443943) (lf 125358687682646) (lf 127005338443943) (lf 127005338443943)) (lf 14564335815) (lf 13208337187768711561254) (lf 3244349)))) (node (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 139653412798566) (lf 128105521160357) (lf 128105521160357)) (lf 13758980291) (lf 66527500754985)) (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (lf 97318457409680) (lf 14430150867) (lf 17114718383)) (node (node (lf 6789122479188201341064) (lf 17046741118) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124061) (lf 12765570287405265141786) (lf 1720444884831944766)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13624713411) (lf 23622975520) (lf 3424537))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 14832738507) (lf 16040960227)) (node (node (lf 46731190542357) (lf 3195259) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 121510599237843) (lf 1007667)) (node (node (lf 102814874558611) (lf 14362402902) (lf 102814874558611) (lf 102814874558611)) (lf 4228341815) (lf 999919527894007962) (lf 17249042680)) (node (node (lf 3422871587) (lf 102266795671606) (lf 3422871587) (lf 3422871587)) (lf 13758931139) (lf 55531981545509) (lf 3227943))) (node (node (node (lf 1679517) (lf 3342687) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 7449731147) (lf 68727060930661)) (node (node (lf 47830836387863) (lf 3506559) (lf 47830836387863) (lf 47830836387863)) (lf 12416639145) (lf 47834326425623) (lf 136904835801273)) (node (node (lf 4093911069) (lf 10201735192) (lf 4093911069) (lf 4093911069)) (lf 96114251522628260181950494) (lf 8523604059) (lf 3383707)) (node (node (lf 56627600613411) (lf 136351925076026) (lf 56627600613411) (lf 56627600613411)) (lf 14430036163) (lf 1062977070778040516) (lf 3359031))) (node (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 7583965263) (lf 1135037413527748780)) (node (node (lf 118209782145171) (lf 14228168788) (lf 118209782145171) (lf 118209782145171)) (lf 94902964506261946789871642) (lf 999917878962077846) (lf 1711436586065690684)) (node (node (lf 6375612447) (lf 15436226662) (lf 6375612447) (lf 6375612447)) (lf 175926021685296) (lf 140202699612375) (lf 3293455)) (node (node (lf 1035923583082487942) (lf 138552827412566) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15638077637) (lf 128108608643271) (lf 3350935))))) (node (node (node (node (node (lf 548899) (lf 3506497) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 136354072559706) (lf 26940786663461) (lf 26940786663461)) (lf 972891882010476680) (lf 1071984270166999206)) (node (node (lf 270353) (lf 3342701) (lf 270353) (lf 270353)) (lf 12819226791) (lf 1728595) (lf 69826572574799)) (node (node (lf 7896026205551489900678) (lf 15301640197) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105016045559979) (lf 16711885015) (lf 141304224653501)) (node (node (lf 6375596055) (lf 16912449553) (lf 6375596055) (lf 6375596055)) (lf 1597507) (lf 140202699579551) (lf 3195157))) (node (node (node (lf 1613957) (lf 3260747) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 139654620758136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14698504387) (lf 136904835916005)) (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840803) (lf 14430134467) (lf 62129856946225)) (node (node (lf 7969822190145161560200) (lf 10200743943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107741) (lf 122610379350171) (lf 141304358887615)) (node (node (lf 2214830105) (lf 100066832859176) (lf 2214830105) (lf 2214830105)) (lf 15235342531) (lf 6913024067) (lf 3195163))) (node (node (node (lf 368657) (lf 3424599) (lf 368657) (lf 368657)) (lf 4094042157) (lf 14832738501) (lf 15906463915)) (node (node (lf 10537312403) (lf 3391869) (lf 10537312403) (lf 10537312403)) (lf 1396149973036711958) (lf 121510599237829) (lf 1859795)) (node (node (lf 120409073901723) (lf 15435874311) (lf 120409073901723) (lf 120409073901723)) (lf 4228309023) (lf 139103053766813) (lf 3227907)) (node (node (lf 55528088969251) (lf 126456051843126) (lf 55528088969251) (lf 55528088969251)) (lf 125908377182403) (lf 13134550210374361710628) (lf 3424553))) (node (node (node (lf 647185) (lf 3490145) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 14027448519) (lf 68726792429645)) (node (node (lf 84022336846697872777953286) (lf 1089553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297241) (lf 1540282755446259734) (lf 1153058409375531192)) (node (node (lf 10805813397) (lf 12482723857) (lf 10805813397) (lf 10805813397)) (lf 140200551866527) (lf 8523604047) (lf 3326217)) (node (node (lf 56628003266595) (lf 125358553464916) (lf 56628003266595) (lf 56628003266595)) (lf 118211393151171) (lf 1892455) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3490115) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929608) (lf 15301738596) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1044953874766004360) (lf 1071983720075411622)) (node (node (lf 1319057) (lf 3342703) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 5704933395) (lf 13503521126143398363182)) (node (node (lf 10330320810210796666888) (lf 917509) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466222637226) (lf 14564368537) (lf 140754468831420)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 6644342851) (lf 1144036915530023070) (lf 3162391))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 5167996997) (lf 136904835915945)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 12416491669) (lf 1744981) (lf 62129722499121)) (node (node (lf 50029859659795) (lf 12214255623) (lf 50029859659795) (lf 50029859659795)) (lf 16980091067) (lf 122610245066955) (lf 140754603065534)) (node (node (lf 88521290514576) (lf 119858042454056) (lf 88521290514576) (lf 88521290514576)) (lf 1613893) (lf 1876195) (lf 3391779))) (node (node (node (lf 630813) (lf 3359067) (lf 630813) (lf 630813)) (lf 7315365933) (lf 1695823) (lf 15235375275)) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (lf 105015777091735) (lf 990910679573217428) (lf 25233924200)) (node (node (lf 981886983952629915) (lf 16643981319) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576148527) (lf 995415378645057692) (lf 3326211)) (node (node (lf 10773348923200854310916) (lf 139650191573046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125908377247941) (lf 128108474425541) (lf 3260715))) (node (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 14966972619) (lf 16980484325)) (node (node (lf 100615582834835) (lf 11274616837) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 119311441649815) (lf 8389615675)) (node (node (lf 14832345237) (lf 14362001425) (lf 14832345237) (lf 14832345237)) (lf 1144019321196298414) (lf 52232909938719) (lf 3260685)) (node (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8486466157489704943750) (lf 13208364209916567371846) (lf 3522875)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 15435956326) (lf 128104447402149) (lf 128104447402149)) (lf 113813212455107) (lf 57731273498665)) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (lf 7583703085) (lf 6107586627) (lf 16040911055)) (node (node (lf 1261025489527668744) (lf 16912449541) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104466155389082) (lf 1794139) (lf 69826438225983)) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (lf 6644392003) (lf 23623090208) (lf 3326231))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (lf 12550774955) (lf 7315497029) (lf 15638241449)) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (lf 12349374612) (lf 1531270608053633044) (lf 13577312604388730732592)) (node (node (lf 10404368998033204142098) (lf 14227767303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091037) (lf 999920078253867162) (lf 141304359002361)) (node (node (lf 2885984291) (lf 136350717116456) (lf 2885984291) (lf 2885984291)) (lf 55531042086981) (lf 1859779) (lf 3309861))) (node (node (node (lf 1417361) (lf 3539291) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 7449747535) (lf 129757540335786)) (node (node (lf 30238247673875) (lf 3408255) (lf 30238247673875) (lf 30238247673875)) (lf 101167352037526) (lf 1761367) (lf 141303956185305)) (node (node (lf 1946378261) (lf 17046683655) (lf 1946378261) (lf 1946378261)) (lf 69823216705567) (lf 1826911) (lf 3482023)) (node (node (lf 1026915284316102788) (lf 125356808634426) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 56630687948871) (lf 130307766132901) (lf 3178801))) (node (node (node (lf 1433735) (lf 3539301) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 16040845519) (lf 16980484269)) (node (node (lf 118209782161559) (lf 12482723845) (lf 118209782161559) (lf 118209782161559)) (lf 33539064487963) (lf 8191327264458147414166) (lf 13946306041455445753914)) (node (node (lf 2214846491) (lf 15301640209) (lf 2214846491) (lf 2214846491)) (lf 4228358193) (lf 69825364418591) (lf 3211535)) (node (node (lf 127005875314855) (lf 126458199326806) (lf 127005875314855) (lf 127005875314855)) (lf 15638143175) (lf 13208364209916567142438) (lf 3277117)))) (node (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 128105521160329) (lf 16643981424) (lf 128105521160329) (lf 128105521160329)) (lf 14698520779) (lf 66528037642341)) (node (node (lf 3422740499) (lf 3359091) (lf 3422740499) (lf 3422740499)) (lf 97318323159184) (lf 14698586323) (lf 140203773452495)) (node (node (lf 7969714099905612644488) (lf 139271) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107771) (lf 12765696389844703002650) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 10201464856) (lf 1318945) (lf 1318945)) (lf 14161584323) (lf 1859683) (lf 3473689))) (node (node (node (lf 9740061023700435124228) (lf 3490133) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703019) (lf 15906480331) (lf 16040960203)) (node (node (lf 10182728842672787832836) (lf 3219847) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 34638307680295) (lf 119311307530437) (lf 811091)) (node (node (lf 120407060603027) (lf 14630469639) (lf 120407060603027) (lf 120407060603027)) (lf 4228341807) (lf 121510733455565) (lf 3162371)) (node (node (lf 6644097059) (lf 116560447045686) (lf 6644097059) (lf 6644097059)) (lf 14295802051) (lf 59930430971973) (lf 3309863))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 6375989319) (lf 62129722662989)) (node (node (lf 47832447000599) (lf 3539327) (lf 47832447000599) (lf 47832447000599)) (lf 12416639129) (lf 52232641372183) (lf 140754200363224)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 105015911309487) (lf 6376087583) (lf 3178761)) (node (node (lf 30239724216359) (lf 138550948364346) (lf 30239724216359) (lf 30239724216359)) (lf 15503777987) (lf 1062977070778040484) (lf 3408183))) (node (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 7583965261) (lf 1957999)) (node (node (lf 118209782210711) (lf 14362001413) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 999917328870719638) (lf 208915598884924)) (node (node (lf 2080595991) (lf 917521) (lf 2080595991) (lf 2080595991)) (lf 175926021685280) (lf 122610245099679) (lf 3326223)) (node (node (lf 1035927981128999046) (lf 139652339056726) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 15638143173) (lf 131407277777095) (lf 3375425))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 138553095848026) (lf 22542605918217) (lf 22542605918217)) (lf 1044949476048404616) (lf 8781695141208057757862)) (node (node (lf 401425) (lf 3162479) (lf 401425) (lf 401425)) (lf 16040452263) (lf 5839167571) (lf 69826572574767)) (node (node (lf 7896026205551422750854) (lf 15301910628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105016045559963) (lf 14564384921) (lf 141304224522429)) (node (node (lf 6375858207) (lf 16912621692) (lf 6375858207) (lf 6375858207)) (lf 4765294659) (lf 1144036915530088654) (lf 3227925))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123400) (lf 139654889193596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 14430134419) (lf 62129856913489)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 11658900734477227884572) (lf 121510733439179) (lf 141304358756543)) (node (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (lf 14161633475) (lf 6913024035) (lf 3244315))) (node (node (node (lf 630801) (lf 3473751) (lf 630801) (lf 630801)) (lf 7315267629) (lf 15906480325) (lf 16040878283)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (lf 1396146124410372118) (lf 121510599237781) (lf 1851602)) (node (node (lf 120409073868947) (lf 15436144742) (lf 120409073868947) (lf 120409073868947)) (lf 8523341879) (lf 139103053717709) (lf 3260675)) (node (node (lf 55528357404707) (lf 12214730806) (lf 55528357404707) (lf 55528357404707)) (lf 14295867589) (lf 13134568224772871192612) (lf 3457321))) (node (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (lf 1433647) (lf 14966989007) (lf 68726792429613)) (node (node (lf 84023517438318590189256710) (lf 1187973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416524441) (lf 12617996332616565440534) (lf 1153058409375531192)) (node (node (lf 12684894365) (lf 12483436602) (lf 12684894365) (lf 12684894365)) (lf 140200551833775) (lf 8523603999) (lf 3178765)) (node (node (lf 56628540137507) (lf 126458065109076) (lf 56628540137507) (lf 56628540137507)) (lf 127007486173379) (lf 61029808365607) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331913224) (lf 136354743648356) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1663051) (lf 1908841)) (node (node (lf 1450129) (lf 3375473) (lf 1450129) (lf 1450129)) (lf 3288719401) (lf 6107619411) (lf 13503584177088541343790)) (node (node (lf 1261025489527685140) (lf 1089648) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 104466222637210) (lf 136903762026649) (lf 140754468700348)) (node (node (lf 10671579287) (lf 100065759117336) (lf 10671579287) (lf 10671579287)) (lf 5033746499) (lf 1144036915261587614) (lf 3211543))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (lf 1342097980676988962) (lf 7315497035) (lf 15638257833)) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (lf 12684927125) (lf 46734814781461) (lf 13577312605488510992464)) (node (node (lf 50031738740763) (lf 12214919222) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021037) (lf 122610245001371) (lf 140754602934462)) (node (node (lf 88521290481808) (lf 125355600674856) (lf 88521290481808) (lf 88521290481808)) (lf 46734412128323) (lf 15369789635) (lf 3178789))) (node (node (node (lf 630829) (lf 3391835) (lf 630829) (lf 630829)) (lf 90673421238059478307651620) (lf 5436465227) (lf 130857723248842)) (node (node (lf 14295474325) (lf 3539325) (lf 14295474325) (lf 14295474325)) (lf 105015642742935) (lf 972894631594852500) (lf 3080313)) (node (node (lf 981886983818403986) (lf 16644104312) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576148511) (lf 1135028616763703452) (lf 3350935)) (node (node (lf 11611218085) (lf 116560715481146) (lf 11611218085) (lf 11611218085)) (lf 8412670172895966150788) (lf 128108474425509) (lf 3309867))) (node (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 16040714443) (lf 15906676941)) (node (node (lf 118207768879251) (lf 11275378728) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424628641944) (lf 118211661586583) (lf 8523833435)) (node (node (lf 14832607389) (lf 14362484822) (lf 14832607389) (lf 14832607389)) (lf 1144019321196298398) (lf 69825364451407) (lf 3293453)) (node (node (lf 88859811120685952352403462) (lf 139652204838996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14564253893) (lf 13208364209916567371814) (lf 3178813)))) (node (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 13893214411) (lf 66528037642343)) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 6107586579) (lf 16040911023)) (node (node (lf 119307280507029) (lf 16912523388) (lf 119307280507029) (lf 119307280507029)) (lf 1548349) (lf 52232909905947) (lf 1720444884832075870)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 97322144410151951708749891) (lf 193520355377184) (lf 3375385))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (lf 12550791339) (lf 14027432139) (lf 16712016041)) (node (node (lf 46730922074131) (lf 3539321) (lf 46730922074131) (lf 46730922074131)) (lf 12617810068) (lf 1531270608053633044) (lf 1007715)) (node (node (lf 102815008792731) (lf 14228185172) (lf 102815008792731) (lf 102815008792731)) (lf 1135011022429847708) (lf 999920078253801626) (lf 17249059068)) (node (node (lf 3422855203) (lf 138549740404776) (lf 3422855203) (lf 3422855203)) (lf 11953868503918561476612) (lf 1876069) (lf 3162407))) (node (node (node (lf 1679505) (lf 3162463) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 5302214727) (lf 130857051963562)) (node (node (lf 47830433718291) (lf 3441023) (lf 47830433718291) (lf 47830433718291)) (lf 855785096552431766) (lf 52232641470535) (lf 141303956185273)) (node (node (lf 4093878299) (lf 17046757502) (lf 4093878299) (lf 4093878299)) (lf 69823216672815) (lf 6376087639) (lf 3514795)) (node (node (lf 1368103) (lf 126456320278586) (lf 1368103) (lf 1368103)) (lf 12027664488512300269574) (lf 128108474179749) (lf 3211569))) (node (node (node (lf 1695879) (lf 3359079) (lf 1695879) (lf 1695879)) (lf 91277957943850287122169894) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 12483338298) (lf 100615985488019) (lf 100615985488019)) (lf 67624059232299) (lf 999917878962176150) (lf 2072701)) (node (node (lf 2214846487) (lf 15302008932) (lf 2214846487) (lf 2214846487)) (lf 4228358177) (lf 105785658223678075989245982) (lf 3244303)) (node (node (lf 127005875364007) (lf 14362214486) (lf 127005875364007) (lf 127005875364007)) (lf 14564253833) (lf 13208364209366475784230) (lf 3277119)))) (node (node (node (node (lf 1122437) (lf 3162443) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 16912449648) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 5570224147) (lf 3391859) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 14295916739) (lf 140203773452463)) (node (node (lf 7969822190145161576596) (lf 1187847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 12765696388194831515674) (lf 1720444884026638398)) (node (node (lf 2214846489) (lf 136349643374616) (lf 2214846489) (lf 2214846489)) (lf 15235326147) (lf 6913040483) (lf 3490073))) (node (node (node (lf 11342651529) (lf 3539285) (lf 11342651529) (lf 11342651529)) (lf 3020251173) (lf 14027432133) (lf 16040960171)) (node (node (lf 86321931657363) (lf 3277179) (lf 86321931657363) (lf 86321931657363)) (lf 34638307680279) (lf 119311307530389) (lf 811059)) (node (node (lf 120409073885339) (lf 14630838362) (lf 120409073885339) (lf 120409073885339)) (lf 4228341791) (lf 139103053766869) (lf 3187075)) (node (node (lf 3422904355) (lf 117659958689846) (lf 3422904355) (lf 3422904355)) (lf 15369543875) (lf 59930162274341) (lf 3326247))) (node (node (node (lf 918828892453732484) (lf 3408225) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 7449731143) (lf 62129722662957)) (node (node (lf 30238650327059) (lf 1105925) (lf 30238650327059) (lf 30238650327059)) (lf 16711622839) (lf 1540282755446358086) (lf 140754200363192)) (node (node (lf 10537361557) (lf 11275477032) (lf 10537361557) (lf 10537361557)) (lf 105015911309471) (lf 6376054863) (lf 3211529)) (node (node (lf 56628003282983) (lf 139650460008506) (lf 56628003282983) (lf 56628003282983)) (lf 14430101703) (lf 1044961022799544484) (lf 3424567))) (node (node (node (lf 927837191354318982) (lf 3506535) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 12396716465226540220432) (lf 69826572574823)) (node (node (lf 6715326495144419672198) (lf 14362386518) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 14564384981) (lf 1711436586065690684)) (node (node (lf 4228112411) (lf 1187952) (lf 4228112411) (lf 4228112411)) (lf 1441185969645944864) (lf 140202699612367) (lf 3358995)) (node (node (lf 8486322024707362447494) (lf 125358956118106) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14564237449) (lf 128108608413863) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a4069803f05ce141c09080c117b92f7e45686cc97bb237c00a83db00252f6e46b8bd996961b2a5ebc6590bb52f560eb860c97a7155c2ca4bd187a218325e7c35116e92e563678b9511592f363678b2517972b9c456483d907a2f26366875711692f1e12f805e978b16740eb86049787188448283cb099e128424f8012978314445dfc2eb0dc12ef617586de977716c43014bb98df22ede56e88c2976b14243714bb38c1e18c43158ba4976315845d74b2f965e24425d7c3470e352eb655d84de975722c44224a7b94f6137a5d4c8d310812cbe3be88e905d62cbc5d3c5110dc12cbe0698ba70daa2cba5d3c77d11d22e3e17585110dc52cbe5a2862b165e23b448481d703c22ab44784b2f8c1e18c43158b8f165d2e965d28908971f24245c78904974b2b3448247f78ef2222c3fb47f1917a1fc25d1c49d0d8d2de62d686c696b7051c0594b3388a62d6a42bc4c9056d1e7e45c88568f3b007400c84b88f3313fc27b477d8f32244400c80170d9e22d43ab879f17251d3e035874f0ef91e66069879901ba2de4478879d16462ccc48a8735121a246459183390032005c0d58561022a1e5c3cd875b0ea62344400886117431c7c5cec3810d5216625bcc0d30f3203744788b9d0f3b06ac00c8017022a1e743aa87c716f12e7e24785570a392e7647881ab002e006408a879b0ea620043cb875b11a22c8c19c837d16ea246439a8361122a0c7447a4b9b828e14ea5b3cb6709712cfe41b88c710bd1e6647e80d3003a006400b81ab022a1e643cd87510ea620dc4308b9b15462cfa5cdc5550b292e661e884fc972f0b7c3714b958ea220dc25c4b93835604525c8c32d0e212e3e5b98acc971b051c18a47c98eb21f225c5c6890e2d1f1645887c4971306641428370970f159438f4acd803a006c5664b858796176a520ca4110712e0e33f8b818b3e17b25bfc59f0be52df62cf867f0c2217ba5bdc1f50c092de655682df03ae2cbc36f4b7786c20c3a5bac5610e352dce5ab87c296e3160c34e872a96df0f8c3014b6d83ea2bc25b5cadd10b92da6142807e96cf20e42cd8b658ea62182538ca7111a12d8e2ad859496c30f442f64b5f85be1b825aec79f0eae22d43674b5b88aa1c5a597c01b002e183c31b8b2e96b32d2438b4b57918e21ba5aac8b516a7219c3cf4ae1946619fc5704b51968e1b325a7c7db169b234c3fe4b4b8ea622ba5a4cadf14651e8e45c87a2968f22bc4588800968b18dc5724b4383320dca5a0c71b08c21c6259fc4b911f11e9645e87a4967b196c59dc61115492ce62b086cf15be1c6a59bc4df08be1c5a59ac75b11a21c6a599c6ed0dd223d41b0891896630cb41874b2f841623b2592c01d00322c92596c1d10c6a1772595c6990e552ca64598a930bdd2c9e1e6805e964b121c25a4b2385be0b4a590c31d0df92c7e3aa87c6963b15e458dc4230a752c6633c805e962f0fa427e4b158da22c4e37e8b11915a2c3e46388c4961b14043714ab1803a00645584b0b893613e2584c5050db92c1e3a88878960b156c38d4ac19582082a565cacb0f8d2c0e57f87da960319f43024aff8eb62bf645586ce95f7109429d4af9896a2bde41b8af58ea222b43674af395be1b3a578c2db05a92bbe3ab883c95db0f4427c4aeb896a2ba6439889710752b9e463883695cb0ba43714ae38cfe1b4c570c71915bf22ac56ec8d311a12b562cf8ad495b7196c4824ad98bda2b5e55488aa95ab007400d8ad38b8a2a6654c86d095a322bc4588892959f15ec27e47498e9204d2566c59f0b892b2e44b88b28f7722a43dd47e78eb61f9a564c75b11561b42563c3e3155d2b0656087c6958b0f2c2064ac38c4a1b72560c75511661b42559c66d0e191f3600e801b00322acc1f188ad155e1d4447c883710de12d435e85c50f992afe28586dc957b0f5426f84610bd92aee42288b111ad2ae63bb8ab79152206a559caab15652ad6247856907aa137a559c6d112212ac624484b4955f126c27f84f88f9b24142d586270c111d263d487490f9a08ba556c2df05a92aae1f1862b0a0a182436284f89553234c43b4aa7888a017a552c59f0b852a6e21d8a9a9547126c28084f6954311cc144807e953f10f429c4a9d841221dc46987c0953710f43854a9990de231c4564a9781c603845244a958fc22a4e44b887c952302d42594a8f86ca16143994a8d89421b1a545c30f033214d2544c1470a692a1e1d985c0950b22cc2e08a838eaa21ca540c0dd058929fe0f082c294fb13842598a7b94e2210253cc4490c9d29de32486c694eb190c3634a738b621b1a538c75b106929be42084de94db12ac254801294d7150c02f4a698662294a533c6510cae098c21e805e94cb141c27c4a638eea1d0e02887430ed11cf639e800694c316d4212865494bf16d40094a5d800e014439e88b90ecd296e1618a599156295e46987da94ab18742e14a538cea19cc02f4a51884615fc2994a4f86a21c62526c3e309e5292e20f83aa9493079c0f48a47800e01ac3a088bd0ee929163ba806a94871be4520c753119128fe44e88d3115528f61cf839b0c9d28ee1e885f2947312942538012946f18743664a35819a133a519c6170d9528c606682b4945f07442ef4a2d93ce185c4f44a2b9456283c50b8611143928ae5158a0b0c2e2832515c6130c3a2852514c0210152057c0a4806d00bd) (q (ReplayFast.packedGroup 6 0x262c2aa8091011601bc491805711ce141465a897b0cfe2de44bb86110b3e32ec1e7840507a213c42f6887b0ea6235c38f833905a60b6417181fa997716d43634caf8b6225ea64ac98b12d6155464a8caf1306262c35c86b712d632d44bd867f197532fe048808b00ae239c202840b075a183c655863110ee25dc1e7875b147a21b465ec6590b8132ee65a897b0a0a02440458cbd080a102c1d68cab197612c265ec92311ce0f4427886c714be16b40598977016a184425985ed19772aa441a4caf995e1b3a65cc3e312f532be64a86b90d6e135448f8081115622b4457875b0ea21d4c43b88d1106e2184258859308f629cc4bd867f0c2e1c7c2f785ed04e20d641c38ab987ae2ae40354c95995e32544c14b6596ca1b2a657ccaf196f32d44bd4c939926217265ac091011632ce1f1862b0a0a102a657c67f0e2e234446b875b0ea622ac43d8caf1466260c6558cb18a0a1b8a657c67f0e2e23443ad885d115632b45198982995b0bac637895a9957183c318863712ee257c2cf8ca983c217ba583c1e10d8617bc583889e994f0b0c652c8d70fbf22c43ef4ca391ae3286458887a993f2d7c4b14c9d91b62bbc2584c9b95ee12ca5f5cbeb0da1326633f897b192f16c43274c9595fa324e3ad88d1175d324605a84b6991f03d40914a7d80ae014c2a947579092219c3f145218a4201b403885890a4a29f42aa87569917210c463889e8eaf1b1c645898314e625ac4b7848700e2248c3ab85af07da024404585110c62256c20381ab075a2f74258475792d625bc2888c8f12b61b6c31b81ab12be25fc14b859510be21943a88757106e201461c838318bb0c5c62e4c8f8122022c64683a5073e101a646c091011601c4491805711ce0fb41e78406991725ac4b786cf090e248c47388ab115a1d6c3a88841106e138461c80d3016a02cc52f4c7b9246239c2d9801298bf16ac3634a7d92d625bc63d898314fa1554046808b1912256c08e80b518bd32260d586cf190f16545b2cb65115d31ee038806d00ae014c63d858f0e6a154a63dcc7b0dc1321619c871a99070c5c37e4a7b94f630e2640c1e118ff0a5c1064c7d87a2101263dc96b12de121c2aa807100da015c029858f0aa61cd45af82eb12c631e64ad8c7781ba06ac2708c7590821d6c42e859498e720dc3a88c7190be31be0d5859494fb25ac2aa807100da015c029858f0aa631bc4c1873514f931be4b780d318db121c635c4e115ff2bfc4204c678d261cb253ec08d011601b44918a7d18ce260c5af810505d60492633c0d312de121c048808b09c221043ad8835115612c41d68c6698d3183c3684c678da2183c2064a7d81a625bc05a848714f9148602b80530a421532632cba91155318e42480dd06760a7c3ab87e3058931860e1865900aa239c336897f12ee07542e182e90c3a260a62fcaf71871317605a82b298b708e432a4c5980da014c058814a98af03742704c5580da248c057810097932f244244c53811a022c0368923023a049416680af020d314641a80dd189f1d6c42084e0875301bc02a872d0e561c3438583a9060a08e21d4c07100ae194c32885230752109a626c06f00da0cb45af836a98970ba44af8c49852e1ac2623c48709613116047808b05c62f8a621c4ab029131061e88406987f19f43954c3d85c60b5261dc2e90dbd30e624384b2986f2a642e14a3f8d8628fc3684c35868230ce0d5837c8eb31d644034c318ac21c5a617c4870966290437f4c2d8356043a615c2df056130a630986ca984f023c04581f5043d3096248873c98470374610c33b0589307e1d684d0983b19643884c1b83c217ca60cc48b091a297260bc2c5022630563ed88d30f2d304e48f88e3010202dc05d8a5c98230c5c1584c0f868e0b22606c33905b11d0645e8740981706ac1c14c098352298e531806a980f0f442714c0581ba138a601c24904860e0a600c0dd058d2ffe2f2808f011601bc4918637044608a4171820097fb068c1a2838097f70ba41144bf9923e238c04080d501b229225fbca9712c52fd6317860297e71d9c0284bf18af625ba575c22312bd290e52188ae8e7f2bac2e0473d8e7e1cf25f5cbeb11692fbe30e897e97db23345f5caef09652c762518b1c97871b1c1d38bc30a4e1c2a532c0f514c91c761a0871c97d322e440f4be7873610e41e74be5893a14d25f1c1f5044d2f36221843f0bb52f0e54d8426961711141e74af993e618444fa4a6b894614ec29984fd015a15140a44a398a8a29aa3e6c3e10c051f1e2818b0a8eab28e44768b2f0036005c3aa88fd179a23e43e38b2f0efa23a428680cd17851d563e68b2f0efa23a4069801d0032141c3aa8909158e0f8c57c88f88eab28e44768b2f0c3628e44768b2f01a6006c00b8be30d9a23c4459875517ce0b523e6cb2f147223b43be88e90036005c3e688fd179a23e428680cd17861f1e36888b30eaa1f1c107829712192f0e46f801517851f36597877d11d20b744788a3911da034c00d801717ca1b445f188b312121d543e68be78f8e075c1054be5947223b4597862312192f8e5978a3911da006c00b81e115812be627c848515f12f863778bae94731df44748be10a1a28e25f0c77d11d2034c01f82e70242033451cc8f9147223f45e68b2e97bb20dc3a8885f0b2928e63be88e901a6141c46f801517ba28e427c4bdd8efa) (ReplayFast.packedGroup 6 0x13da562c09101162b126acc3d109bd355e46c86b31aa7225c44a4d518b5a19b46a8897b1aa6355631385da9aa7015c02983cb0a99354602980570a9a1794634809101160f2c2028d5107461b1a6a8c92300e20fb46a7c49b0d8d353624d84f29a9716ac0e886290bbd35261d684b09a8f0d0438c4d45907a12c26a1c0dd18ae0d1c3ab82c498b70cb45594bc380de015403880b505be0acc15a86df0e12173c5e18c5a9a831afc1614d3f858a2a5c1614d3d8eee01aa69dcad90d95207e45c881f082134c6349872a98d325cc02980570a9a1434634850b130531a64ad84c509fe25bc247855718d222c46984d398356166a69bc8af1162218469ac55718dd34c64308c6e98d302440458845115e137c1e88c69080d34a65b5859496cb06ac5b2859498a72c0c162475b90ce21923a8c963067212ec36788ab115a1d6c3a887db108221bc6298d2912de13dc06982c50d7e1b1c69884cf056e0eb40e185d112ee18742e24d3180da248c06680c901fd34a6048808d0116123c2ab8c8909c2137c4ad8cdd81a60f4466e4c538982126c629896f12b634962ab8c889a1f015c0298d0f0aa1348624d8a4c998728cc51b8cc312f5346636284bb1246239c52f85ad028e25dc29d865b0c9a1c0418b83129a1f015c0298553093a1b1c53b833900a6015c2a9849d130e12ec49188e712fe1cec52f85ad028e25dc29d865b0c9a0c4c18b870119fe23144ad875103561ffc1be4c4b83a20bba53bcc4b09761ccc186830f1a1a316453b4d0d8a52051c275c4eb0d8d34065888700998716ac4bb4c798cb61702625c7070976015c02985530aa2127439986c709d6051c29d864b062913ae49188e714bd12ee03689230aaa13ac6258d0d1a32260c63c896305be33fc25d872716463494080885f01921d4415988c51a4112ee63c89631a32260c16f8d0d09d6343c625807100da01540298b5f098e12ec2c482b30a4a0cdc363836119861cb263cc4eb1a32260c6878d0d189625bc2aa807100da31e439385890a4a261c692885d10be1d6c3a88841118a33fc4ad8c570d72340267fc08d011633fa692c08d011616540d5895b19ff142c1758cfe98f3312c4b78d19130613ac68789870aaa01c40368d250dba143c63c895b0b121ae436080dd035614942ca885d10be1d6c3a887db118a0b1459086fd0672259c18b830e9a4b15542758c4b12de343c4c38d19130634344bf892311ce183c69483171a6a34c43a8886f1a4a25cc24e86c70b3a16b452f89770192196c15b81c30b85349624786eb1a4a1be432d89769a6334644c184eb0aaa34c269acd19130613ac2aa88c50ea234c642f8d309a67123c62b4d318b2a06ac4ad8d2f8a162efa694c60f0c6e257c14b8d29118a1d443ff889106f60ce4396867d0d62196c4bb8d251a5b16b4695c4850d8d34a637e87010d72196c69289769a4f1ae42704d2598f2348e31886dc98f3143c63c4d21862e13ac4bf8d0f130e1bf438086eb0cb625cc4bb8d1f8b5a2e8a68ec6eb1905337666e811c9a37034c2704d1995ea343c4c3897f1a1a13ac03880571642259c68c86f90dfa196432d831712ee16b45d18d1b0c9e109c24f86c69a371ca43638c59061d3466687898712fe13ac2aa808d0116015447386eb12e61274644895b0a1a34643808317019a049426782b705ce0f2c0ea4d198a1a196c4bb83cb14692c863768b209a2f0d843964d1597522172689c6bb05852bd657a88c49a231d4446286f89a1f312c275807100da14fc2c44d0d989601c4036858e9a1719fc38b4a43946e196c5214d038b3e306a66fcaa91185336e35f85ee9897336c6258cdf0aaa01c4036858d0a4a340a684c8d11a0f234c4474d039a06261a682c6a10c9d340e4b1898b0dd201bc0368373175e23443ad88c31a031bf418b831d198133fe066812499fb33bc3634cfb976e1bf267cc6cf130533de37c8bb70e2d336e66d897e99eb290c3664cdb9896337c4c3898b09d61554374849b19ea230c3ad88d10e2e19fc66d897a99eb1be432d8b7912ed2d6633f8b5899e72f6c38b4cf18e6e1b82677c0fb14bd33b633f8ceb94e625ea674c7c9041d339e2ca86fd19cb2c3c42f4ce3811a022c07a8ce185ca048a66fc4eb00e201b429f858c99bb13242024cdb89362b1c66cc0fb18f61b1a669c6a30b25312e27584ff0aaa13ac02980570af61544625898319a6335e644895a99a713ac048808b1246239c6698aaf080a03bc1de801299ab0cec4b34cd3811a022c27880cd0239334619c82c298971cd428086dd1896318631b895e98971cd428086dd093632d4625863112ed312e4bd859f0e6a1b7430786e112fe2efc16f895b12c606ac0f0829718c21cb433e85ef10ee1d6c3fe888f0706312c18b86590e19318639a86e11246239c19c8c4d07021c343ff86c70ea2297c4378c611995333e19c86b10cfa1cb2666c7c510c1332e06482b699930ddc2ca4cc7819a0bba290c1ab12b513ae02b80530a4213ac2bd854c89d713ac4bf4cc58d8e330e3248314992b14245df47538e2e1c7c3788339198113ae02b80530a9a14842518b790a42015c029854d0946149464a89630ea6260c4bb861d0d9622ac3ad887711a213aa660c30f12cd13ae539897713161554048808b00ae239c4bd867f0b3e17bc65d871f0bda075c1e7833907a2101427582d88ea7))) (q (q (ReplayFast.packedGroup 6 0x167c2758a7d1b0a13546c785ed10f2231c4628d189b1f183c6b94d8d8122022c63e4d8b875a0f2c4bb859f0cb6362630885c09a33261c53e8d851a321be432d8d6312ed34664c3852114fa127437689671a321b1a6c3c2970d6536162858a7c9b070ce416b4d818cfa19fc395898a9aff18c4206840b077e0fb26bec52114e629b6473892314d935ee048808b11ae22c44228c4109bd35b62858d629aa322c441c4d0d8d6e1be267fc6e91a2133f639a8d3094ef2ba42e047e5916221c2276ca6d0d8d13ae4b784ed13061414290896f09461b1c03784eb09da260c3f287350a4225bc25d872f094613dc37082cd00da1cac1b58d0d0c8e14ea3f2c52112de128c25d84f711ce248c67e87e4903722c43cd47e5931612ec290896f09da260c27584a309e60f4427b806f00da258c1b9834719fe1c1c4bf87e50dc6183c363859d0bf6354466c897b14ee23623f2c97f1316258c06984a310360b143f2880911ba3544363481b92c60a7c4b382eb103533fe4b184bb0a4225bc25184ed130613dc27983470dc21b7465a896300da248c67f82eb01fd33fe4bd860f07a2034c0568d6d12ce18c414f897712fe0b1454a8b8289d713ac276898312de014c02b85010aa513ae2908a7d09da260c25d896f094613dc275806f00da248c67f895b01fe02b46bd898b0d8e14ec32387330e56343c1b54d7b894613dc05689631af60ce41a88d6d12cd35ee25184f7015a034c4c389630e2601bc0368373035635b44b3831d053e0df45a782c49adb0c543638d6b8c9a14ea690c2970701335636084b289d725bc27689830976014c02b8553154603ec29084eb12dd330e27f8d2089d7128c2754cb982b616525adc8090fc92b6656c8c2889db13b44b74ad98b3e2b6253bca930bd913b6276897e8ea30f4406984fc89db13b427f875089db29dc3a88a7d09da32e466188b3112e21f4364806f00da16c42d68a2b16b60dca5b0c64d06252d6e491806f0b6208044bd88e714be16744b18521094612ec047808b00da2d8427e83d10be60fd40f0895f044e088c1568b5b06d52d86473892314be148425d806f00da02b429d836b0c8e19343958707062529de2908a7d09da258c65c8cc3115e22c446b88b3112e21f466a859d094612ec0368d5113161ccc53b867d0b5a25dc30e85b10c8e25ec5b08a6a9aa3239c4918cd90e321bc44b38a5f028e14ec677c64d0629336633f8cae99ab335466c4cdd828e297a66ac33914ee335266cc347131529de25d8a770e5d32e6634852089db12ec29084a30ea232e44bd8a331166225c43e88af116220044308c6912f6185c473892309da33bc27e44ed8b3a25ec1e884ed0be617b40eb850705b2256c19c81ab0b361aa41c04cb98976148425183e319b213f2634c4a30d8d1f6e2ce86c68ea3148425184bb09ee1d444c584bb0a42128c65c86cb1166225c43e87db01f613cc1e886c70b3a31ec6b5897a95c70b1435d87188fb71d444c58cb90d9622ac46987db12c6034c29084a318d20b1435d8ae319d531a61a38962903701b449180ff015a0c3a3a8c4bb0a42128c65c86cb115e22c443088011166225c43e84f309ee1d4407788e712461b1c1d280128ea3128c036892312b61d4407f80ad0a760f440d5859b07c625ec363859d0c8e17b439986a90eef0ce41c0475191ce248c67e452180a6015c2a68d5112ee31a44b98091011a022c290898312fe18743a8896f091e155c3658d371156256c469884109be33742704751897631a43a88d2112f51d4625d8c6912e635444bb8d6d0a42260c4bf87771316126c27983d109ee187447389230b3e28cc459889710fa17b433e87330e561c1c67e87508eef18742ad877712f619fc6bc47778bca34844b7848f0ab61bbc48f80811af21b2c3438685115a22bc45588c71162234c427886111ae21042ca871b02f201ac3bb88a91036137c28c838f07b135e63778cf29aef137c2f68d759526211a6b9c0910116248c038840b081a0ef41f64ac9959221da6b8cbdb0e353166196836a8a4335b463484bb0a4231644c5872b0e5e1a4c33e8c4d9ae21964626870c9ae325ec4bf86dd0c1e18dc4af8d711162224c6244d7190f62d7c65589629983354c4014c599ada14846a88c6912fe25cc2ad86ef18b20c5c6608963068e2ebc46888d30ffa1b846adc37d06f606ac14b895b05da257a660c6e105ca0b8c4ad895f03560a5c1c18807900e2024434859498b325cc2ad86ef12ee1c3432c8d5b06720d04660896718b229d41864d5b8122022c65b897b0c2219fc676871b07a2236444b88950d620a5c4af8637081532de31586dc8a4335b46a8897718d225cc25d87070e6a262c4bf86ef0ab614844b7849b1ab613cc1e88cb719db18445c18ca30e3514866b689730e6a262c2ad86ef12fe1c1c634848f19da235c46a88d11162231c4698845109e1ff428e812719823564048808d0116101420584c90c6e257c14b83810dae04942904ced92e6156c3778b750e2e330462c8cec9adf33fc4ad4d6d80a6015c2a84c998cfa32626b5c67f0bd9354602980571aa215426b4c8b1115e1b3a6b3c33905a13596312860497b32c845ec88c89ac718c45624d618cfe25fa6afc60f1589330619c8341198135761d68d4499730244045860f0c2e32e42054d5b867201b4029834112ce0c3c0a58c59015a) (ReplayFast.packedGroup 6 0x2f94299826302c22a6c02f436f832a0664551436d86de01e41b64b4d8356315c1be8b4d1081322e464886119721bf2626c5750e3521f643d887d1162225c46b87e11a261c625ffc29706820dea5fbc5490a8e017a5e4c55b1911086610d821908192f0e2af859908a2137a5b4c19906e12b5e30986cd15ae17ca59dc2b5056205ac0684a7d853e29d619d82c2913f227c3614a6f806a2da252fc4a30a69221e24d8501099921ce220870a90e30da42c2872e90df253c03f477391721dca432c50b140921163618c8b09bd20e6010802509a11d9e4bd8767131613b410384bb106f1a4c3c9c73b0e551dd657a86f88ecf13b44c386e9040e260c4bb84eb0102238c2b085290d9622b445788c71162231443088d70dfa1be42c9859518622dd40ad824d0cb61994599827500a21a343b385fd9172221a294cbef130513b6103898312ee13b45f784bb040e260c290897b09d614fc4b5848709aa024404586cb1a8a14a445688af11560eb44ad8513118e22c44698405081a20dc400884107a217f431784b309c6137c4af897f021615844c5873306723482294c97b09d6148429f896b090e081c4c186cb1a8a22b445788ab0766231c45888d3106e218442084b30eea1584294898a8eeb042448f88e309be13842c98595012a11440ac83d910722062294c521097616c4349872b0e06193c29386c689db13ac290853f12d6121c26a8207130625dc25d891f0102238c309859f0a52144c08484ed1852351445688b311560ecc463889711a620dc43e8841096617b455e85f309c6137c1398a97012a158c3b4c06b01ca1de4445879289db081c4c189770c262f2427582070a4214fc26a896b090e12ec4c185290a260f444bb86131a8a0ed40458091075a101c61488ad118e20dc2598845131622bc45888011166225c43e889510de0f4c1ea859f0bca247c047808111c625fc31c886509c2158c3b485ef03ae13b4173821f0386170c32f80510ece22e43b9806b05221acc2c881d70b3e184c48f808f01160204471821f0386170c32f86ad00a21d9c45c877300d609c41c044ed816a247c046808b0102239c49188e3017229241738963023603b452f84ec8ed330a445788b110c220044598897112a22b4463886f0c26247c04088e30cfa1a0c0358775117a1da4438859b0d461aa4552887300a205741c1487384920dfc19c873290e3020447185910352014432f82950d69219605a808d0116034c173811a908b02d44c18977185222cc44b887d07a60f542cf86130bca247c046808b0102238c2b084e101a6046c4bf86390cfe0b845fb85ee907322f43c280bc8f3712c457485c48a5325dc4b585291316167c30985e5090e135448f80910116020403680531246238c0388c291a8a22cc45583ad0766225c4698d8d10fa21042028abd0be6138c1f681d701a62a5c00884a90742258c29d81490ea70d8416c45298c26121c2b08c291a8a22ac1d688d31b1a29ba103c97f1afa25ec29489770c22167c10384eb0a4229f429f896b090e12ec03788e700e2015c3a9898b0d42158433f8d7707a236341e78a3d197e1c0c64f475392fe25ec39a872f1b023132294c20709d635f426a80910116248c0388d7e840f29f4294873509761cbc19c8d7d12f625fc6c0820710f221dc43d88c711a622c4437888f0ffa1d4c3cd420792fe29f4294873509761cbc19c8d7d12f636041038837107220ec46388b1112e1ffc448875310e61e6e4bb859f0c2214444ad8c33062e1c3432c85c30d62070c14b8bff12bd081e4bf852114fa14a439a84bb0e5e0ce46be897b1b0213ac29f896b090e1e6c4588871108a081c288895b18ae06ac4b1859510ca219c4028c33062e1c3432c866d05be0ac44bb81c316751e6e2438091011620043a989770b3e18442f684b109660f441d68511080e256c36d8c5d18651d4e40087350cda1c3418b8d5b0c621b7a103c52114fa13ac29f896b090e12c46be897b14fa25fc2948735040e183c30c86df05d2257a103c3ad0a4229f425d84eb1afa25ec29f896b12fe14a439a8d810a22256c0d588450f3621c4048808b0ea60f441e984dd080e18c431b897712be167c1da8c2d0bde044c0ed82071826234632f85c28ea712ec2908d7d12f625fc53e87351b021cbc275853f12d6121c27185ed01ba167c4b184b312ee0d845e1452989d635f453e85210a7e25ac243806f00e2262c35085610a521c1c38186d50ea6235c4688d7b1162234c1d68839108a217425c851109c21654085895a8ea735f44bd897f0cfe1484275856111ce248c38b87530de214ac4b38cdd0c9d14a62758d7d12f629f4290853f12d6262c2b0897f0cfe32b438b871f0de20ce44b3832d061e1c34186852914e932b6243808d0116235c46888b111a620e4422885d096613842ca8cad016a042c6c2c0d30236256a6b1c7350e5529f653e897e98631ba46184d198dd21be253ec52114fa12744c384eb1afa25ec26a84bb00de01b447389231b0a363c6c8867d0cfe36044c58d0f0e66259c19c836b063a346446488c51162231c438887b0ffe356c6b189770b3e1b1c6c58a5f099e029c16a8d8d03ae17ca6cbc6591b2b0a5c35a4d939642259a6c8c4eb1afa25ec4c38a7d1b0a13546c78d6d1ae618dc4bb895f0b3e196c6c88d8d075a170443788c7112231226c8cd7d12f6)) (q (ReplayFast.packedGroup 6 0x26ea706c3510e35340e50989b91436340c4e64b8388ea1a8456ac0790b1d162e01180210569161e2c5807b0b0d255e03b80730b1d254e37686e913bd253e24f8cba9297065c08049478d721aec27087578eae0b1a4a1c3bd080924fe2d986029277187c3118a0e926f265c06e89c0926716d4009492f924e1be2495c4cf02da132a473c4bb0a7a239a493c6eb0dda274a1e0c39b078223fa491c60507ea1832490c05b0291245e01b80350c19240e2cf81e1109217cc26dc4db058d23fe32788bb0cf523ee31186cc91ef18444d848e78a46150445d805e91cb0324470c2b50566097c0ea48df8a16234e31586e2918f0cec1bd48c1884a0eaa45fc50b117b18c437148bb8c9e095c32b48b9853e0cec0f082c311632d3c1bd48a983c2083462b803a914f072455248958b2e225435a48a58c222e0a451c61315a9004e4878012914323fc453489f91f6229244ec8f31145225e48b88a09117244c44f486b92362272433c8eb112d2166485888a90a7241c435484f91de219a426c8f710b11fee481885284f3239c427425191ca2132018c01f0061009e4708026802b00543fd407f84f20942020c01f008100ee041803a807b020c01e403b805200ea01ec0290079003e007807e801b003403f40139296004a453c93b0025229649b8012914724bc00948a192a6004a44fc94f002522764ab8012912f249c009488b928e004a435c9430025219e495801290b324cc0094853927e004a427c92300252136490801280eb01d4009407380e6004a01bc037002500d601a8012806300c40094027804e004a3fdc8df002501de03b8012806700cc00940518ff60142003c7fb000d1e563fd87948f7f1fec3df47658ff61d923c5c7fb0f151eae3fd87aa80d72164035474b90b21d2a3b1c8590ec51db6445876c8e9b222c3a6474791161d1a416c88b1059209644588248e8b22a43a247b391521eca3c8c8a90f211e1e45487868ec322a43b0480b917a202a24cc8bd0931208645e88208f6322f43d84785917a1e123dbc8b90f6d1e3645c878c8f5b22c43d64849918e227a1cbc8c7072d093e463824e8383231c0e04833918e213a3f4c8c70fd11e0646987808ee3234c3b8480991a62132052c80901491fb640487ec8f4320243d0477990ce1de2418c86710a52036433884884ef225c13b46f5917e1bd2405c8bb0de91f4e46086f48d87229c36147d1914a1b0a3d6c8a10d851e0644e86c28eff228c36145a990d616a224cc83109311dee4198498872f202c1cb4779901a0e5a13bc7d304ed093e3e8824e83831eb40e040a58f0202923b8c77f014901ae3bd806a8edb1de403540518ee201423b5c76b00a11d363b68050800f1d34003474b8e96001a3a3c747000d1d163a280069c17185c4bf890f0c1e186c4d981d10796177c36285af1296004c06484d1056e05bc2f182630892017a54bc02b152d29260168a4895af167c56b4de58b5a379238ec6f10e390ea639a83a8979f1bc45e746e585da1b926dcc2ed1b71039e01580e68533021c14c4a4f8de2293a0e6c01b0399072e00d81ca81d300ac07440e5805603920f6c02d03d907ae01681ea83df00b40f743d7805e0f5a1ecc02f07b10ee600e83b8876f00741db403b802e00ea23fc08908fd00f600b803c817b006405e4e098dd21c62703c63119610946047825099c714246714c458c5a3112585c02516150fb601b83ec8907024424140d18042034214ec08f053906be04681ae808300c402041b1811a06c2550c037154103fe01980fe820300cc080410580660412081c033020507fe01a81fe83f300d40fc41078066041a14dc08f053506b604681ac83fb00d40fe4201806a08020fdc03503f50f3e01283ce83ab008c0ea4be7804a2f9a702c6330dc5301e16482c503ae1b04603860a9c071afc15081cb0b850946128829a9c0316b433785dc9bff108c2994dfd8af214ca6fdc3eb0c1937e668487189bef108c3274df5884616c434a864e9be716c43064df1884611da6f7c4a309e5231646286ce9bdb00fc0924deb95e630c26f4c6450a71379e1e485e29bcb19bc32784390bb5231646288ac9bc7064c1874de1891e27826efca530e19377611a830c8ee71dcc0354ddb882e193a6ecc27504e60b0a6ebc3591bab159c38d476f80a221643b74dd38ad6374624784de9b9f1af42e04895912a225c4314dcd8dd21bea6e5c59f13c937261f1862f17751fde3fb806a8e831d0400348af915e1662409c8a91025371e136826b0585371611b830c9b871b0462b4811917a20426e0c6370dbd1b9631b85110dc936fe01f811a9b7b1a4c3024dbb8cb216b42ee4db9807e14440914db78dd61be26dac0dd132536ce55d8c56918b231c46286fa9b63094c1864daf8d261cca6d6c67d177536ae0f385a70bdd36a631b85050dc935e62ad8d789b4f0f6c27c4da5894613da6d1c3bf0bb536862bd87329b3f0eb423c84049b3b18cc36f4d078cb6363a43bcd0710ed366e31b8cb09b3318dc3714d9188420eaa693c48f13c522be23c840a908322ac4698841115e22c446b8d270e2d363e35886fb1b172c3c4484d818792176a6bfc06b0ee61d726bec6590d6935ee32c8650902f22e440b4d5b8d26279a690c5c30b9216841db4cdd83ea0b4243dc8b110f617ba65fc61f189132b614f835105fd327e24e853f0e1e) (ReplayFast.packedGroup 6 0x1ac2688c6e90cb634447f04feb85be0b427eec02f1fb93f86374867f1fd21c5c22e802f0e323f840c386110b3e196c7df874f103a3f9422e83870ac20f5a7f4c6e91fcf196c5dc4d119a2222427eec7431fb93f962e08fe39506232c37c4fe18cfe184432d827104da2df443b86b09fbf063c07f4fdd88ba3f6e0c38a449fb30b1413882c6964f1334267816f164d3f5e31086cc9fab003c0194fd38ade2e2a7e8c3ad09953f3e244851c9f9b18744d74fcb8cb61aba334c76f0cd13f2646188090a311fb63f688ce9f8f2bbc3e84fc585220dea7e1c48713513f061d68c909f7f022404386b29f7b1bc41a98fbb8d0e1c6258cc67716313ee62d68023004a3ad27dbc02f0056138a7dac75d00753ece028882e9e8316ac7a04fb186821bc4799871a9f5f17b435e84de9f5b3ea45f98fab8cc21be27d4c3210df93e9e18f86630df53e965d58d511d86042c61c4fa3875a311a7d0cd5117561d6c61c8e791d853e7e67286f88d1b22343464f9d83560e027cdc09519353e660f08e2c9f2f071477b4f958b4e076c2f74f298c4e3ca27c9c74303460a3c5224f918ec21daa7c7c75910d13e362c9817b0b353e2e23e84350d5d3e2624484b09f0f126c27f84ca9f0b02540734f838b3e286a7c0c50309993dfe136820c9efb127429f84cc9ef713fc2664f798a2222f27bbc4390a713dd658787dc9ee718c42ee4f71893612747174f6f8922137a7b6cbab09cd3dae6728592910702247124669910619a27b4c6250dc53d9e1e88f65890e137a7b1c62b16dd234e28888d299c303d42848ce09ec30e4c1ec4f5f8e0614ca7aec80910b93d6e20685db0812110c7acc46509053d5e1e883aa9eab142c7874f499e9214ca7a9c47d0b253d4625586c69e9f0f2c7404f4d825614725e8c1d717a13d2e0c980b29e93064c29c4f4783ee18325ddcbbb13e93d163f487fe94b3186c0f086cd14b238b27a1ccc314013d063138b6e9e7f19b43884e138de2384a79ecb21119e1d6479c4f3b8cce229a743c29f1d0d3ce61a08f309e6f0bf418082a702693cd630d81e114b7296c3664f339e5a2352798c31d18653cbe36788ad1e5b2c3c5904f2b9d4617ba794c5ab17093c9e24d84ce9e4b05a40924f2393ce19fc4f4491d8822209c028891d000d3c860be809b02693c7e1e584ce9e3b061c2af8a449e37167c30a85c49e33143c3704f179e02233211fc1b5047e08ba78ac78d01c93c4e04a849309c13c4600c80170efa0442787c3cb09953c36249809b09c13c2e0bc8594966f15cc59b4f0988be137a783c573175a2e2a599c56516653c1646d8f0383563c063ad85949dff11e42c94efd8e1e1c3433c8a389df71dcc5228eef193612c41da83b317e602e43a04ef983923bde3b98a451dee3bbc64d4ef7817602dc5f98ed30e813bd61f184fc9de7168c2d087409de315847614ee78b5a3b9a777c48b091a1d02776c50509ed3bae2b08d0a9dd31dcc69e87451da62fca105c03b04153b9e33685dc9a4714446914ee5890e27f2771c0f51dc3141c1f184f887d70fac75d4edf8106021c1074edd8456194276dc26f04e6082276cc38d10913b5e18b812705fd3b563b98bf3076a12e2769c48b075e12c2726c2c51bb239340734ed18a0e13da599cb330b25338e4b1895b19c625ba767c5b10ca13b362828cb69d97241c2d685e09d93144465b4ec78a0a1032762cd5310753b0e24384e09d8303744c64ebf890e1eb275ec1a90b293aee007800d00693ae62d686710bc1327e32e847d0d5d20e629f870f0e16098c24e8839193e3ae40b5805f153614e40548e109d73127429f8eb78a16133275ac66d0bc13ace33f8a4e961318c45844eb18916123439e4885892e1d12335c66b00a22212757c5010db93ab64bc894514c53aae0d581129d53126c2818ea781ea13da752c49510913a8e0ef81db148d3a863b9880e9d3f03d416941ef841e08340d981ee9d3b205c4074e9b852e302a74cc497092a04bc5234e97877202f43c588149d2b05bc2a64e9395761c5a748cb7518663a3e3ac88dc9d1b38341a881e1194a38b2745c29706f53a263c387a69d0f0d441624e859092235438b4e8398ae271a740c66d0bb539fe2d586250c0539f62d585da9cf70d541a98a629cf3042c2ca4e77853e392273ac42b082139ce28782e50dc139c606982d29cdf04c452e4e6d8e821e3c0724e6b86762732734c50b196d399e04480850b3139961728ba6904b1ea441284109cc7167c34989d69cc327cc2ab89fe92e725cc007800d0ff5397e3c08afc9cbb0a5c45c4e5b8772001c40a4e598772207c4074d5b8b3e356a72bc59f0d26280272ac6cf1409054e0bb809b02a604ca729c823082139462cf85a31c8d393e37886f3141139363c88d3c9c973834724c84911a9391e017845707b2001c40e4e45876a12c2721c4110e8a208a720c8ad0b3e212271fc55713a138f634989f49c7729143c280bc9c7320842084e37891e138271ac6f10dde274a719c6f11c1d38be7178e318ab615844f84e2f93fa155c5044e2d853e0b0a715c2330ca538a62c18585001d389e23384710815389623e847b14c5388e06e84e49c43284c31089b89c3f01f42368657117608e270ec62116c9386e238846d0755386601b803309f1385e0cb81049c2b11c41f64e0f9c1e384e1a0871a9c23064c0a44e0f975e)))) (q (q (q (ReplayFast.packedGroup 6 0x5b487ac2b3056e0ba40ea50f1801200d413c8a53066a19cc33a866d00ea00c414d90f5056243c40ea50f580120cd401b803100ee0ba40ea82b7019e05b41e7870f0db243ce2418404a1e318dc11350ef837207b2876c5610b2543a62cf8bcb120e416c87450eb89c611742704907954a229c48350e99d46291410482470e85416e0ef8edb0bdd414606d84e102f6043a5e5c1c9120f071452e48eb81ba043a2c5cbcb0969007e07e82d28013007c2c5800905ba23aa479c3e10c1900862d8869720b5002e327840f0a3100260d5858b003e23cc005800905be222c010890705b6213c31086d3116e1d6482883829a7311e469c50e78df61adc2e150e5831e0402871c48f0aae137a870c0d305b131d663a84de8fef1fdc1ad50df81b615b476150dd8526072410450db87be13f286cc3390e5d435e19286fca1ab15c438d50d381fa0b622b9c573171543466888012a19f2eac77850cd891e15ac27050c781a6431a865c34b14c54326377856b0e35431e19c82d2a18b123c861c55709c143062aa872ea17f121c2714b1396261b3a85ec533217711d432750b98d3215fc39950b782f205ec38d50b58d261832853c27d0535244e0fd8287214d242e3ac883e80470a140fd40219216244c00f802100460b7c15a50b186f6416637d902b961e1ffa810c6d31166354c624501183ae0b627dcc3391865242e01080232022242a75ac27104d60dea555c2db05a1242e00580090026242c7dc8896921f16b475a401f803e243a48dc2a3091a2122479c02100464042477c59b08a611fa012c09514b9007e0058009004a222c48d88f30042007c01186cf115622dc52b875920b20c5c1bd837d051a0a5c0ce81ab11de23ac173811b043e034c0eb82c8923700840119011121e002c0048025111623cc19d884d2056225c485c6cf115a2c3c3809099155522c62cd88078d5a0e0a012c02511e60084005800900460ad415b82e905d61b6418b884f10ce004c14b88b106720d1c48d81ab0e5e0e0c2aa88069163002c00480252042002c004802100460ad4174884f00260a5c1758867056e0c5c47980dd121622c4162490b801600240108023056a0ba44278013052e0adc18b837b0ffe2c3c485507f81ba3b0a485c00b0012008401182b7062e23cc35d829f109a40ac4854c078fbe2eac603490b8dfa225a012c009001623cc012829f109a40ac4858896a0b3008401182b6a05700840118ecb865a0ada485c009001600840119059004a1aec010802320fd009647980250042002c004802312160cec42682b7062e0cb444b90b10e0240ac32c8ecaa163002400580210046416615b8317056a23244678b4b0eb21b3c48982e905d6213c4338c0b20a30a5c487502b862e42644874aaba05616b4483490b8042002c004802312161f7c5ad8801116e1b3c858490b8016002482c88011696414447982c303ae0b1406980210016002401182b505d20bac427886703c203744858aab114142ce37586fca163244c15a82b705d60c5c6198866a0b323cc16280d30042007c005800900460adc18b837d033a047482c50af891212ca856c8d71aa2311a303c5b10c0d42ae121837a8c1707cc3054f278a063c9a854c45d0bd9429e13f8650a14b0a241b950a3846e0d8c18a41898312041a850c62d0dc5427e1d98744a13b08dc18a509b8aae315a84cc65b0e010d661ac82c5030a1c6a84bc097026542561ac80d90589424e367909198ca138a847c5ad0bbd423629f908b893a1342844c55b0dde1c6c843c51d210b0ce4093830e8feb1d343fa4f0b8ac63c2a841c0e309c1420652b82c6a0ff320c15b507d8f0222aa83dc0dd10cd2ca60f08b2911f541e619c90778aaa1cca83ac6f106aa37525c3c685170d41ce1c0815b06f541c62188c46a0df41b41be8159187141b60ae8c38a0d7155c5b250698d0a159438b50678cfa1c7a832c1a30b29418e1488dd90d61418618e86faa0570094011902aa0bf0ecc258505d86ae376438c505b846e194282cc1ab10cd415e1a382c29a8f1bc46a35055961e1be4829cae7109216e425841a7834e166a828c6cf1115413e0cc8193062141360d58d6986fa35a4400504b8f5e072a824c5a10b461cf2823c225045209ec14d504585da1b82821c297041141060f08208a07f1ba433f8d8ea07b0a5c463503b8c0640e6304869703f140de2b58be0a06b0494090818903593d662048f59081940ce19c8c66a0633c0c466502f8cb6004a816c3b507662972815c6590cb6178448350298f02230a813c46d0a7140960c8836aa0471a6c39650218a0a228280fc18d035940762b08e32a037199c1918700a03319c4337805ea02f07842d282c701c21d1280ac2eb202703341595011862e0ada6bac4e31aea17ca807c3a3201b11941f6500b87a60f54523500986660cd402f4aa78e1a1c2c1998335154d2f1e386870b0bba05bc5e3500796b61b0a802c39907d9400e43c85eea0030c3c12a83149fff0c7472e4ffd8d5e3fee56886cc9ff307442ee4ff7852e188c3594ff58b3a1b147e885c09fe70c940d283829fe30b147ec83450ee5342638e8d09197d3fbe16f8aad05a2029c1af81009fdb0d841864fe9885a0eda7f0c1d10ce219bc15882b502d6017a6b3c1d71acd3446374865b0b3e184433f8fe90e3234442f6887919422c3c44986fb06ea) (ReplayFast.packedGroup 6 0x1cb416f8c58a2e321243ee8a809c93123c72490c8a2df02bc363516d816a326a8b4c06f0b6207e43024fd1811a022c0368840958b253c5624f2b8542076482b4c8586121c425ebca4506461d0a514c3ad0bb521060928123014e041a2b9c3ad17ae1be2261c66d130d0e66261897b123e024404588e30ae625dc2b083990c1e18bc365895f12fe22b44558b57175228a427284e110820f4435e849309221a1420283d9075a20642e281c50e8128a626185730732183c36588ab17522b744568ae716ae034c4bd897f0c5e257c307856112ee0244046808b190a256c08e8d4912c6038c0708a29075a10141e884df090e3caa514c0b5145212d4795c0cd12d53526045808d05ba048a642c0d312f625fc317895f0c1e15844bb80910116037406d80d712c6321420283ad1a9228a4258896a990b0f442ff84df0d72321416c4d498b620ef45624c7b8b622b1654682789453247c04088e30d721af424887170b8a1a1c34281c5148d0e6626185730ac225dc4bd891f0122022c04088e300ae102c20683d107320eb41e786cf115a22ac5ab8add1752137c27286b90d7a124c24880d30e2e1c6c33e833904ea060c514895b1c46258c16c81f512be18842e281c50e8225fc3428a4494530234045811d018631ec8994573898625ec048808b0c4e2b14205896b07a22bfc243856109bd130e26a891f0122022c04088e30ae6158451488ad116622ac5738a9315ba2ea42618d4912d6121c76184df07a20f4c1ea8d8d08160eb431a84b512be25fc789867f0e2e1c7c35b81831e55130e4bb84c309da3c2c4c34d49879625fc6c6867f1f5d28a626a86cb0ae71794048808b00e2183c8b144c38ac225dc61488ab175222b4573857312b635248b2808d0116121488d84e11b1a034c261910a8ae725dc61488ab175222b4573871309aa01b4038858f1a92459c8b48fd1185222d43ad88ab15ba22b45ab8b4b0c26167c48f808100de01b447180710b82171432c824b22da25cc51489870dd230c46888c8b0cca15cc34580510e8620bc52290b708fe1662514c05500ae1c445f2832d145145b661488ab17522b7445686130b3e247c04088e30dde123c86490cd1af2212426f827501b6035c0db900a9a9325ac24384df1a9236328b5c53312e545a626691678942127c13c4f0b8ac21ba448f808111c630a445688ab116a2d2c5878add0eb6322c68c8c310ae62dd433386650d163c2c5315165819a13328b1c40b200a10328b0c3ed074a0e84327515f8cde0f0c32784730755457618e89baa2b70b8c36f5159865a0c3226dc6c109b5082e4558a570d760b1c07080dd0586060c35b88b315262c7c2f78dd920161dcc0e2875d0415455e46e875906f5008e16a802305a53d1600880d0918f0cec14f88c71e8a0bf28a8c2b5056205ac8a851558562454e194832b00bd4546131805ea29f1d3c446514d8d361cca8a5c62d15c93ebe5548ba91f5d452617482eb0081451e41888daa28b126c28084caa28712ac254889ca28311240b7805e910b1254442445b90661bbc28c8fcf0e36116c0bf809702aa09d43b68d3d148a1ea43a28ef302660a94424513f865e1c3289eca53066a1c3a0f9c1f30c0944ee4b1800d001e227289cc719168242dc1378a44a26f277453a89caa26b007400d85c8a267180c1ee8036a263246c150874497ab0d4452782c30cfa2f52897c0c9019e052a813c49d204e2f92896cb3f187144ae057894aa253256c007800d10cd449e23e90eca24b0b4416a81950201403e206900f0811448e7cc82c3058a078406e899a9f3327d47cc89d0a2430ad40558b3aa23b0a545314d2580de01b4038911d1a4a25ca88ec3ad223a447e2aa8c889edf0e1c7b7511d97ca14cc26880a9084a09e288dc06f00da01c4242849d09be155c4b9506b875a01bc0368071223602d4268849d20d625ca88dc6d3116a2d4c0d5810f09ba2d9288cc3ad1f0d445e32c86a5222b1c44889c31707052a9e18b8c0b12b500260048aa6a01300248044fd580123f5258cc0091631406600490189bbf00246ef4fe180123f825e3c009178d2c9e0048b269dfb002477e43eb80120faa75dc0091d7501d6004807492af00244ab48e78012239a039c00900e500ce004803280ef002403b4035801200d270cc0091c3100de0048036922f002448b4bf780122fda59dc009167528e60048a3880bf002402f4a678012299a529c00914a529a60048a68a22318bc4bd510f82de058c188510d8dde15ac38b510b8a1a0472884c439084d441e12d829aa20b05840a4510384aa1952880c65b154943fe1298238a1f3058c0a54fdb88a63f6a878c66d10a643c4445801321f228da87dc5b1216943e600488b70eb222ac52b88b31aa622b45ab866d10a6004c878888b0c3a09e452981510cb2009c128801521fe227487d8ffd0d6232fc64f847b05220a545f9876f21f21ed47018ff0a1ff002401a803315e20b6416a884f06720b7487ec2971f3a219a87dc00921e2222c009866d10a609e45298659001228dc45b8759116a2d4c4568ae716ae19f419a861d02a200d401b802704a200546f98859154a1a040e182b7016a032c0678867113e06ac6018683021e036476a50f9801228dc4598d530c3a05440198031004e00547fe86b1197e0a54427888301b2038c43388a105ce032c2838120a1ef)) (q (ReplayFast.packedGroup 6 0x3a42d689770bf2260c3098aeb12d61b2c4558a5711662a4c4568b570aaa430c362859d021a069c2e083b317f216d40d981b704f217cc1e884fd01f60b1c4b14bf991662a4c5fc8461116e1d642aa90c309aa16b44bb85f91306184c25d898709da1b142ce891f010201bc03688e300e216d413c80930e821d1440c83d70be609cc69e855d22fe25cc320853297f3430c26a85ad12ee17e44c186130b3a247c47185ed0bde11741eb81b310321d042da917c834f04342d689770bf2260c3098aeb12d61b2c45b875911662a4c4568ae70aaa430c362859d123e020447186590496069c2f685ef07a211740d984fd09e6141c4ad85b522fe09e407d896303d23bda0d3c5ad12ee069c32e897e834f118408685ad12ee16fc2fc89830c262bac4b586cb116e1d6445a875b11662a4c4568ae70aaa430c26a86c50b3a2fe42f983d109e6069c40c83d7072212c2086c5ad12ee17e44c1861315d625ac36588b50eb622cc549855521861354362859d15a630dc1da83b3021a17cc2f783d108ba0f5c27981a7103104362d6859d0bf2260c4bb8613186e1964575896b15a60ecc1da80e90d9622dc3ac88b50eb62d4c4598a930aaa430c26a86c5123e02044718bf90bda0f4422e83d709e6207455b85070eca256c8bf8d3d03ca077c003803d016e06ac086517f8976261c2d684ed0e220c5c0c3817b06f92fe61398bf9030e05ec25d89870b5a13b432c8711062e25fc77cc6a506fd2fe6230867d0976261c2d684ed0cb21c4418b8555123e020452281a722fe262c399897f06721a941bd41a78a0e256c4bf85ad12ee020447186a30cbe069c3a140e98b5a25dc2fc89830c262bac4b586cb11662a4c4568ae70aaa430c26a86c50b3a247c04080d3030a13dc27e83d1074a0fd42f685f30a0e1184139895b1a7a1e4477c8ad307662fe4074917d812609e277cc1d715d625ac2fc89830b5a25dc48f808f0116020447181c30366088c77c895ea18701c42f2918b0b5a25dc2fc89830c262bac4b5896f0d9622ac5d4848700ae460c25d898709da1b14048808b00de01b42038405230e034c2708555218616d48be50c395d625ac24390c2a3170e941f6518986720cec16c8962a30f2bac2d685f90bca023404585b504f218e428982e70182046a8bac24706f53c2e05a8c3896c319643528711062e0dea575c5ad0976261c27686c516c20e7c575918a9a1f0b6410b82d295d712ec4c385ad09da25dc2fc89830b6225ec3098b61075a167461488ad16ae170432c8711062e17140e188b70eb222cc549850d12b60ff4047808b12fe06ac88b83830bde0a5c0eb8aea96c312ec4c385ad09da1b1426885b52311148629f852089d70eb41e58c4712d512ee5b084bb0bca16ac3b344bb92f645d42fc898316c2148425d84eb0dee3c2c614898b115a2c3c8b586f90e021bb418b89671a1e16d439582790c9245e60a38312a2d7196c4bf4b6196c225fa7d9cfb308fd3f96415847e96c345d42fc89830c3a196c36588ad161e16d413c86c500de01b403886f90e021bac376831712e6259c0a38b610a71336632d8fe48bf317e48ba4c8d8eb23a6a31dc5550aae45aa2fcc97f0bf2184465745f9a31e16c44bd863b130e196c688898b12de16dc2fc80910116015c285918319b232341d2840699b317e4288895b040e1b14037806d00e21b6c36a918718e215542ab872b12e6191c299463b8b62463c10386c500de01b403891790e161c3c320863b065a16d48788cd91316358c396836b05be162436f8539015a464631b802299b3081c8bc870f065a259c38586590b6225ec047808b19b2351c46b88d91942354c5be8cbf03ae257c31b82e9044d45e68c7896f0b6225ec2db85f9040e024404580570daa1cd44c5856122f2235c65088a507a2142c8c18406a31f14142fc518d8e16261a2fcc6c5040e17e44b584cb073e462e2669189819209e28c0d02b06f945ee2c684f68bf317e44bf45fb9e0a2eba2fcd17b00ae12b42d6918312ee17e410380910116015420684050c1e1b5c31b85fb074a257c4bd918113161cd44c391870ffe22446ca847d04f207548c48a831196304438051898126257c4bb859d123e020447185c10766241c470832501823a6c4ad51878b3a2d5c58785c30e0246160e18c10a30345fc8c08a9311b245e28c1c39f079d4606048808b081a10142fd83d1114a25ea8bcccd90e2e1bc48bc8966a2ff1b14037806d00e215542b0896f09e613dc2ad83a522fb25cc29a80ad04f145ee2d68977095a17e410386c500de01b403880570cb6261c39a85b10b6a262c4bd8279079e33646c688a5152623646a3896722f215542ad8a8912e545e62da82790d8a01bc03680710e2e1c7c377833912e6051c6778538a2ef051c29c45f98b5a17e44c586e10dba081c4bf8cd922ee261c38586590b6232aa8bbc5f9131625fc4bb8d11195d45ce65187188bf325fc2d685f922e6261c37086dd00aa25dc32d82e905d60b7c4af895b12c60a5c315897b1956078433e872d067216d47ce827921ea20043fe8a57016a03246a882c319aa25aa2fcd173130e1b8436e91770e5a19f42fc85ad12ee196c655c97712f60ba416f895f12c632fc43b8caaa2ef0c5c4c386e106720ba4175895f12b60a5c7ce87ff161e42648bac5ad12ed45ce370820700de01b4387870b0c76) (ReplayFast.packedGroup 6 0x3a41f18b6f0c1a18bc4bf81d72086257a7cbc6bd0d7e414a77bc39912de260c35287670cfa17e436588b70eb222cc58f88ad15ce03a448f808111c60f8c5b784ff0a0e1834317897f12d6256c0eb895f0d0a1a1c14b8f9d21ba08241a58f968733260c2b0897f19120e642b086a50ece19f42fc86cb116a1d6c4558ba911662c7c074808111c6256c286896b090e3af489384df07a2180c306862f03ae257c14b90dd041a297e3a1875f007517e6074860f0c4217e23b3c7670a521a943b38ef7188a297c4af4ef78ece25ec308897e9ae70b7c65847f183aa0ac23b3c76713061fc477b4b638b3e17ba3f8c06f00da01c46bc8ce28ecf1d9c3528339057603a43f8896b0d8e35cc46b88db17561d6c5b191931de135ce07486c700de01b4038919d12de46142518d72a33b01bc03680710ac21c5c3778ce394da25ca5b1c96f19c606ac5b14d7392e635be2ad87168fe303a456247678ece25ec2cf87f1130646744b785610e3e235c46e8bab19421d642f781d712de46e44b5850b12fe35cc31b895f052e3e746b751b98d4a3bc40698aaca33b1fc44c186a50576135467181ab233a236c3ad8ef716c701bc036807109462d8c4b9518581d201bc036807123094676074806f00da01c438c91858dde31a44b947f181d201bc03680710fe11d9e35280e900de01b4038876712be31144c187f18d9622ac56e87f095c72f6c704476795c623545878767130e45ac68c4da5a30a170a3b3c5b715c623743ac88d91aa617943b38da5062e3a2c4bf4da58e22196465f897e95c703a4037806d00e21fc638c871f0dde15844b98c6912dd1a964b186a512be369443e897b0fe2260c7eb88ab15ba2b8a6fcc65f17e521f61a3859f0c2a078443e85ee8fe31a944af87f114bf187c4bf47f192fe36944b183470fe21ff456e871f0ac232d44b747f18d4a257c14b8da50b6e297c27686f712c60d1c48f808120e60e041bd81a3062e1c4432c86b11bf2224c44786b70d761bc43f287df15ba170c82b8b870392077419387f114893696352895f1ac225ec4bf861f14be258c352895f1b4a235c5a58fd7130623743ac88d91aa62eac3f285b709da0d1c48f808111c625fc14b86850d0e2d847ce907307020dec6ca895b034611f42c888830ee6092465a8511101e34848ce896e9b4b01b4037807112c62f848db4c998c56181252fc98722d601b4037807112c6261c8da897323721ba4352895f068e16dc074897f1a221d9c6fc867d193219442128da51fa22ec45d7896f0aaa297a6fccdf9197d46e68dc8986a37b1b3c67fccff115946ee1478772a373258c036806f00e219648da91b792e629b477b46a58d4a25fa8dacbe11fa32edc68c4da580de015413c814704712f862ad8be09743129c3634ae392c60d1c037806d0b6e01c438c8e090e3e351c37789870aaa15844b3897309da25bc25185330a6a10940a382788d4b080c4b183470e2616dc48f808111c63f444c18739146e187445688ab116a22dc5ab8add14ae1d6c3ac8b8715c606ac5d0837d07020c5c12282910ee634f452287af0f76369433f86a51c060b1482b80d503da3bcc0d98c369b4b258c1a38e09130e13b43874ae3930628dc4558ba914ae2b741a3871312b636944b591b515c61c7c06985550ac23dc44b7850309ed46d633e867f12f646dc8da896ea36f03a42b08bb10d721aec26f8bd120ad36964c18a3711562ea456e80e91b4a25bc2b0848709be1c7c1e8867d0cfe2fd44bd4da592b628dc4558a5715ba1874037806d00e2141c8da8ae31af21c7c06989730aaa36928dac0e90cfa19fc4bd862f16dd2e861a3856703462e828d9c50916893f467e891b18c6e46be2828ae4a35b0d1c4258bab0eb2218446b8ba09fa346a44b5896312de15842438fd112b6350c62b86bb23572eac46b8bb09fa30bb42888fd0a353142c5a251a792d6126c77b51a5830e29221e0c3c50781468e38d91a1830613828cfc4871a894676243808d01160bac68d8122a23b0a4488e519b8cc60a543584af795ee311a8ccc5190df2103c32c864ea32f189436f5195a0aa0ee26c9c72f06c2364a8c9c0d31645463e5568372a31312a436351878d0e0d5c704517f8646198c462517d81b615d42704f0988c23c2259bcba915ba2cda544c4ab1511430e46b88d51aa22c3c2b984b0a0c329048574ef781d21b1a66bc6ed20c1333e25380d1056d32be191837a983b114c23086ae97f30d1c5404aeb884a14ca403cccf06f51ee614b83828bf32dec4af44bb865a3072074c0e9195d04360d588070b3103a62fc8983021a03a4861850719ad0e9614f8c20834f0ad40538b3a821b17e44c18aeb0b5a25dc30986cb116e1d644598a93021a430c02b91830976261c276859d0122022c20283d109e217cc0eb81a70e220e944ad83170976261c0d5837d23120cb44b343a5811a022c09182ab0239069e2ce85ad12ee17e44c1861315d61b2c4598a9300ae460c048808b080a0f442f985ed021a430c27883a5081a02340d3895b023a030413c41a78b5a25dc2fc898315d625ac30986cb115a2d5c32c8aa5036616742e083b304e622d45a985e5123e02044718279012625fc31c87410d02080c3af87b9148a00f40f580d90342044a086c10d21861b1427983a509ee03bc13c410d92b616b42fc898301d225dc3098b6481d3))) (q (q (ReplayFast.packedGroup 6 0x33464d896a984f022c047821f03ae0e644c58c2706c225ec396867d16c50ea61d489828bff2b9c5ab8dce875325fc2db84ed0e161c3c32c83170752257c046827912b617fc4b582e70122023c0458a37115a22ac5ab8ae71752349405a82af0452087c31781d712f62b5c2cf83d10b820eb42028507187225ba692c08d04f2256c173808b00de01b40388dbf024a034c283896f100f43148db45ff85ce14340668dec87530e644c586cb052e22cc45b8d530eb2201a13ccd2504f22a0c45983a912f630a44c185ff12fd349613c8a831196261c4bf865b199f03a4037806d00e232ae36386f90dd6338a13cc27912fd31ee19c90770b29311605d90d718271ae464d427981d209e436344bf8c6e103213cc3a912f6184413c89870cb644042cf85c118261cec6228071097e31561d183ec897f0ea44bd861104f2261c32d91010b3e1704609873b075a070c084808f011612fc4af82e90452087c15a86d503ae02ac6c685f3167621fc406911a897f06ac084809101160a5c25f86d7080d12fe15882b5062e02ac1c18b3b100212fc5d58d8d2235311610383ad038604240748091011614148a2840d0dae1b1c2538b3a98270ea44bd8c13130609e44c386110d9622dc3ac88b50eb622ac52b88b31aa622b4587865b22020e644c5891f0102238c0d58c031486322484c859b0d76155460e83251b26258c831888308fa2fcc0c28ff098270e644c583a912f6167c13c89870cb618442e083ad2202070c2db8091011630044af82971e76071460982df12c60784622840d080a32ac1e8867d0be61cb444083390eb23e72622c3ad075225ec2cf80910116141436d850b12de101c4b580dd07a2121c6ba4c138dc21414285896f12d60ac41da83b3062e304c61c8a41213130061748dc084f309e44c185ff83560e644c585b709da1cd4385870f062e1964037806d065a259c2ff896318b20a7c19d872d06fa19f440088030fbe354c5408cbf12de257c458c2e91b5117fe1d4810901d20b7c5af86c70dbe46442748c5484f30ea44bd8c29116e1d644598a930b6e13b4308859f04f206ac2ff8b630bda075c45886590e220c5c196838306fa259c14b83390676257c555896291630ea44bd859f116217022ffc279075225ec61488b70eb222ac5d485b709da18442cf81ab222e17041d685ff116341ac88c896e8bff446c7c38d2512dd09e61d4897b185209e433e88b70eb222d43ad85b709da17fc32c8711062e06ac458463b8d5a166a2ffc3a912f6184461488b31526167c2f683d116c625ac6a986c9021202440458aa50b821abc35891bf075a0ecc23d8243040a072c20287af0a26205c26a83d684f30ea44bd8c29116e1d643648399131616dc27686110b3e042407480910116014c13c863b154a17040e183ad080a144c2ff8c01199e1b1a600c3170e0a3ee439645ff81d201bc02a85fe8c7716dc27680e900de015432c85ff8e220cb411c865084f325ac1d4897b185222ac5d485b709da09e44b784870bfd09e607483db0d8e129c13c45ff87a201bc036807112de0fb426f83a3074218ea1d4c10918f60ea44c18c4512fe28dc4558ba9216a0f8c2ff8c0112de36f4360896301ba470285ad133238530061d48983188a25fc51b88ab14ae42d41f185ff12de36f46008962a387024404584050a2629cc8b4c4a7094a09e26e7cdcf096144ce2db8057079e0e7465d4c45875231ec1cc898b021216dc34991c287530e644c586930c5603a430183a9188a18ac07485b722660b7c4708cb581561b1a622c62b22d10ea61cc898b075231ec4b58cb512de121c31590b5188a0ba44b186df01ba1cd48e089871086212c5878b5b0df2471635d82c6a38703a4048808b00ae180c5b783dd0a260f3c2064c7b929e31ea1d4c399131619648b589870d260ea2873c3231806439a88dc49b223625ba8dfc5a30366170a8dcc91f010246768a78690a16b075c8ce89631b7b25fc6de8983146e22ac45b8ba90eb242d48dc80d305b20ce40d58381052e2bc44af50b581d20e6485a898aa37303a469591c0a33b03a41cc898b03ae25fc8df919d16b622dc51b91b8a37f0e644c580e903ae03748df519d8732262c07481d712fe46743608dbd130628dc4558ba9216a47061e883e309c625ba8cec1d7233946fe4b783e3216946761628339233936f607483991b7a262a8cec0e90732262c8ce91b9930636f63158dbca33b03a41cc898b12fe28dc4558ba90d261ccc306855507a20f8c711896e9ac31a2c704827116c531d60e18c368ecf328c38f46a599f61c621ccc7671ac20e64352896f0ece19f40748f628d4b0e643b386a518ea358477bc2df11bd31d64b58ef712b606ac3b383990cfa3584243856101d218ac30183d118e93bde35283991dee25ec8c2c2e511a535866b0897a87330e644bd8ef79ac21d9a6a4c3b51a892936123824d070517e6219859a8733260c3b3867d0d4a17e436588b70eb20e644b78ef7149a0d2413783810356256c07a8d48949b0e644b789831dee1a943b3867d0bf21b2c4558add00de01b4038919d230a1c6c2aa855b12e6128c52651a7848a0a628cec39912de260c8d3834b0ece1a9433e85f90d9622cc58f919d0d4a1d9c33e85f90d9622cc58f88ad15ce03a448f808111c60f8c5b7860d0c5e25fc0eb895f0d0a43740e28efaa33b) (ReplayFast.packedGroup 6 0x45c5538fc10bc1045e4b7808f1306183c36988b70eb222ac5d4805712ee189c31a895f12fe0a5c03785d703f6363416e8023022e36126c6c96f12b6144c7ce8d8d067243842714d8585660b4418b833906f52a9e15a82b705ba2a9a6afc08f130625ac02b897701d233e436788ad15ce12c41d68a6c99f303a4695408f80ae25dc6b68631011e0b7c4b586df12be381c7bc896f12b606ac671886110d235445d5875919d6261c39a897f13160a5c77890c71f3933ae02b897701d2014c32c8a29188d338e038859499a322cc3674c0983463022667c55b0b2532d65738c4694db02342ed407180de01b40388557236d247e066916709a1201e1d38426811b015c046897689870d8416841ff81ea0b7416a408d8cb2014c2614081834e008a02ac8c91f422332029cccf11922d2c67c8ccf119a1d6c4618809119235440ff896b0dee03a4037806d00aa014c038808112c60b7c045896f090e12cc05a82b3066e0bc43638a6d12e61bac2ab8ebd0b2a3f3c0d581a3012e02f47448132811703a4045408181d202044b7808ba2d21b1a040c1ff12d6333c4648d51175623343ad88cf0eb20204037806d00e2121c25980b501160acc175895b01ba201a045c0e9011a022c037806d00e20aa43638a6d12e6155c8628c571b09238e3748bb08103023c4af896b01d2247c04088e3196a0c5c363848519a20ad4175895b0356302c25984b10b3616541be828f052602ec21887431fb533462428cd0996b03a402982b1056e0bac65a80d099570c7481e4c6185ca3de20ffc05712ee07fc630408f80ae25dc319808f01162fea277c565171512f606682e7056907fe02b897703fe357c27741ff81d207fc25e86c683ff015c4bb81ff01d218d45174bfb83a22fea294c2ed0dc507fe4af852903fe260c311897e98c335b44c14b0184920914104452983fe260c277c05712ee01bc03680710d9a22b458786f90dd6347c4b9439989b6315a13cc1d7160107fe02b8d6d12ed02461768d9880af07fc294827912b60bac3718c6103fe0e644c58ceb0e6a261c67180e900de01b403880571506232c655405783fe0e644c58ceb0e6a261c4bf852904f2256c17586e30c1e338c02b8891161e1be484c86b71b49015e0ff8399131633ac4bf87350a5209e44ad82eb0dc6183c046808b024616dc02a80570cf6338c074809100e232fc33e862b12f6167c2e083ad080a1b1c277916099d707fc13c8bc112b5338e0ff82070cb2338c8b5918c99c707fc1cc898b0e6a45ac4c34c7d863a335c5f8d02b207914a613c895b0a2207fa276c0d3218907fe5f889830a521b2c4568ae704f2256c07486c7090a07fc15a80b5019a13b208bc0910116034c08b8c7d09c507fe67581ff12c603a4363827912b6260c5f885290d9622ac5d4808d011601bc0368071055e046c06980f512de43146714ceb81d21b1c242827912b6260c5f885290d9622b457382b32026334605a84ed896625aa0ffcbf103fe16dc02a8cd109da0cec4b387f1865a1fc2276c1ff130614a436588b70eb225fc668895f052e0dec18b8bfd17e222ac52b88b31aa622b457385b709da09e44ad891f01020acc38880b5019a19644b58d95197e11542598c390d8212347264cd183fe260c5f885290d9622ac52b88ad16ae364c4b38cd103ae33ac1618d9703860cb41584ceb9b26259c5f881ff06720cb415881c317e2260c29481ff0d9622b45ab85b709da01b4029832d16620acc38880a9029619645368aa519d5365e0ff85b709da14a435f84bb0b853346045808f17e2087c0e182271b26259c0ff89830a521b2c4568b570b6e13b41968cd09b2707fc4c18bf10a521b2c4558a57115a2d5c2db84ed04f2256c047808d01160cec14f82c3058a075c0698227043e046c0e182af19a31c4432c8aa522212fc64c1852903fe1b2c4558a5712fe16dc276827912b62fc44b38cd112c60a7c19d82c31b260b9c4af4d9392c622dc3ac88b31aa6247c04088e3207a0a5c0ee831706320c6c5fe87111c4a365a668c27905ba256a5f8c27912b62fc416e896297e30bc44c18529073207fc36588b70eb222cc58f8d5312fe16dc276827912b6247c04082e7065a257c38882970cb21ad4358845508fa2ff45f891b90ee607843ae8c27807608325f8c1ff12fe0a5c45b875911662c7c37b85290102238c1a181dd06f641cc86e87f58fea0c9a0ffc73b03fd2fbe28684cc87531adc2e0420b8d7633420ffc98317de260c1d489870da645ac4568b0f0732262c4558ba914ae309c4af827912b601bc036807117e20b744b1820b12f61be435c86bb0dd625cc0ff8d92841722b458781e115ae082c37c4d25819a0ada105c3d103c222cc5498b6308be22ac52b83991316247c040806f00da238c03886bb0dd6082c163897312de034c567c4a3159d2fc68b588ad161e335c4b38399131622ac5d48a5711662a4c613895f123e0204037806d11c601c437c86b90d761bac4b98d2512c607fc6c9897b03c22d8c56b82c30cfa117c19c873104162fc26c9c0e90d26183439583d10aaa15ec26f896e83ff075c0ff9033058534961cc898b06c20b443968c6703ae19f45b1897a984f1b4c8b588ad116622ac5ab8b0f1526295c66b89670df209e44ad82e722d6023c046808b0d6e1ae435d85c30386087c0eb8c2712c60b1c069811b016a)) (q (ReplayFast.packedGroup 6 0x23d44b2872f032e3d2c628c9bb18a226446e082b29e970b6415b82b3042207ea628c6b70d7235dc1e983d518ae210c4238ae7152612cc2f780b71491242e0298025226644f435c870d066640241968bf7087638d44e789df121645ac2da872f0e5a21342aa84750d3600347a581970b0a02d415580c105a62744259899118a226ea8b5c6550c9e0a0c11c4dc18d6e0b7417582e71b8226ea485c053004a1c341969133227a38d44ef833317ee273c804843b062e46441448699184206540c8890a9b83276c55389a692170ce435c91670caa1b142da884d016602d40608991035612cc485837c9843014c006800f109900960299133227a1aec35c86b705e2393c3798971120224f46108317066640243848bf7085210ec4f18dc1140a45ac19c915f232219f414486990d2625cc50083691466185c4e088b3115622dc6a28a9314ae1d6464d837d06f617b46d582c503520a541c38024a323459c329516b9c9e1cb43798e4f18ce280417886b90d6e19f434d869922be25cc5198617115a22cc45588b51a8a2b9c5498ba90eb612cc2f785ed070e45ac397518d867634fa8b5c1730c2e24044b886b90aaa16145b28ebd0b2627c423d84e11e2629248b4c0e5017a1e143c74dc180a644cc89e82f11c9e1bcc61083330e12402421d83170d72457c6e0872f18ce1cb42aa847514021a6c4b981970b0a2c8c4f889c1067639745a689ad0dca265a6e0c2f11b82459c32a4dc180a60c5c17886c50b6a16c43fd8a0122ce194c1448699001a0da40ca8191138202cc72e82ab1b8226b28b3c2810471308602986f3226644f46ef854913c60bc4386915f02da054455989ff0cb2459c4e09169140a0acc37986b90d6e0bac1748997135a0cec14b861f1f3a20043ff87e51aa21f7c2ff85c309660ecc1da8c20a2d31bcc49e890112e21aec35c86b70c3a30dc3658d45038622b445988ab116e0ecc1da82b916ae2b9c6a98a570eb212cc61089ad05ce265c19d9063191206ac05b82c3058a307460191bf030a3ba2610c6f3127a25c435d801b012a30828b3c6b7056e0acc0e182db05be26b45028623186d457e4ec86f3140544f602985430a8a40246ef513380a644f4385513180a60cb46ef870f223705b4159511980a60f2c78785db0bbe24ac224826100bd3d2e36281971e95445e23583a1084d04a63a18741017204a4052511581f60b62888c0110201440634f87329c3f063c70f50e586161952870c28905021942819c199206542d63138604a12f04fc189506b87be13ca21bc4370886193a819c1910a69390672086caa05307840f381caa0470c8c805c29506f53fa65f9876b0ee61ecc70190629fbf100c2038fdb807e144a7eac51f0a32060484b4fd387a243ea7e0c0f900e53ee60ca80b29f67158424386e911ae235446d8d5117562c3c3ad8c471872137c68c86fd21da0ed40ae83d50cce3eca7d4c0eb00e533de3748cf69f4f02840994fa59f4a16527d1c15512393e860d188829e9b351c5db8cd69e77335c5db8e129d77155c2c94ead8b3e196c751c4871d1340a437c4e51832a0daa723c53b0a66058c0a44e3380b2154a712c9d90cb6275270fc0ad02913836029872f195a1caa6e7c33b1e6136f6029800d1fa936a62cf8da89b13167c6c44da98bda185430889b29b4b118c29d853302c611042a9446388c610dc2414d9797ce14ec2998163088a154a6c9c1f105a136360d681af02ca00fc0904d85890e211436183d507a635b65ad8d3e9abf0d9c8114b2b8b062caa67cc053001e003444b4ceb8812102c21f83ce99c709f41134cad832a2a8262cc28717952f5607e84f69797014c75d49038c2a240a594c29f17a910562da84148a9f014c0af805e8a97152c02d854e958b1afc898401b80362f2a553c61b165129be017900a94db00b47514415882a457a1e0c39f0781262e4848eac930f0bc471949838dda3ea24bfc6ed1f4d25ee3798f4c914f18544534977871e391a4b7c3951ca125ae23a8e1e92cf185479d496381123f6a4afc6ef1fa5256e3788e0c923f1bc465647cd87123fa2290c27f047113ae0568fde840f1024232840c822f014c006800f10b103a63e6808a811f1a4c328408d815a4392045c053001a003c48b407180a629ba037c9ed144e3bc44fd406d8d6e1c5a02bc3511c59014e029808b12dd014e0368053130e015c08b896a80af01bc02b897701d229b403689830d9e22b45738fa280df01b44c1808f12c6015c4bb80e90c1e18d431386d312be25fc4bd88ad11660a5c0f08ae7163e0824046807080a7023c4b1806d1306015c4bb80e900a61b3c32c88ad11662b9c58f806f0c1e18d4313895f12fe25ec14b81e1041201c60e184eb0bc101be029865900ae25dc07485db19d60f2c4b5406d811e258c02b89771ada18c44b5808b12de121c0378f7912b601b44c3807118a233aa037c96f05d6256c0d5805712ee35b44b5863100da261c6758ae710be338a036c05712ee35b44b58487040e258c037806d12fe14844c587350e1e0c5c1968c5912ce1cbc19d85551699148606e81ab0ac246b4778408f81d22b14047411780ae25dc1e5898301d2148404685db0c1e18d448f86d312be25fc4ad88b7052e06ac3ac9114811f023c4c1896b00ae25dc0748d5f0c1e18d4369895f12fe22b445b829715ce1d640468cf90116) (ReplayFast.packedGroup 6 0x17a787d2191e1d4ace32c86f8a563292416152afa1a2214a84bd153212d4ab61428372820f063c0568106a557184c5648b6295d712a4575434f869a0d3c52252a9834216540c28112a54f196c61b439990861f741cc52a5988e12c424489f0a5470a9c3c052a1826225da94fc5ab0c06183431481f8a53b18bc94dc5b10d262dba94cd2190a06459294bc5031f420334266844517ee402494ac1cf05711fe640488aa86b71fe41ad5199961e20cc8cc4fa1819a3c9a737cfa1070104ae0958e6ea5270a140fc529197ce101a946c58525194a3e6618ac70b0a160c6de528d8b062f2a911c5ab244544560fb9114a51700d416c47ed8fda0bfa944cbf3250f1e8c099506b89fe41aa942c00f07ca38a2929c36901ee0b62903c69d240d445686982d9222a494c940d25d250200ca869c36921a54a0e62c8608a5030fa43064bdd97ba12ca93fc19908ea0a2493ec00d001e21aa93dc2d50c1a49e634b86951b7949de3da81cca4eb1ecc3b546018b0a03f403c86011c5213f42538072a4e710948b5527185b63372937c2971b1d49b6007800d11410fae0fb83eb09f949ae18d8882a4d3188c4d852678ee61d7401e52658e761cba5a8c62316a23eb2917c31d1e6248bc3ff5263862e0ae214dc227044a096414d52618d321cca92fc2db1b2549762d98032a4b72cec068925980b2075292bcb0f1b6d49560fb836705a1494e34e869f1b7949460e991510bc138a671484a509f9493e1b08732a49b08e43295091890e4244365524b81960aca924c1f505a9491e2b086e915ea1bf436788ab116a2b743ad8cc916e9490e9218534a48b12745f292438a6604fc20e805ea4831f7c3d685a51a7d48fe36286571176148291ec4a90956216291dc2e505c6010291cc5011a9948de1978ddca46b18dc28582e30dc5449601a9124a4671c343858547201148c65fe8882a45f2c3c907522d887219527d6c2971f3925fe59089d086ab1bcc45688ab161e2b747de922d06aa1a142b7871686ab0d544bf86f31f5948b64558add1f7a22b4587897f0de61c6c5a085711f5b1dcc7d6522b80821012914c69f0e59489e189819102954896186831306ca052a911c62701d14886198832f00bd487e387870b06622c6290ec347137d486e32d8db6998f0ac466382b6a433126c250849f114145d61269174a1570924855521794a61c4290acadf1a8d484e396872f050611d400652118616459a907c515124e1bf25f7c0c317dd45068a089af0c36282a8a0c6130c4226c2029c053228145260299148a2a3014c8a8515580a64552004c0530011402602990089633014c58c501980a640626efc0531bbd3f860298fe0978f014c5e34b2780a62c9a77ec0531df920e6029883887d7014c1f5400d80a60032007c053001d38a60298e2897ef014c5fb4a3980a628e2020c05300812a860298aa080bf014c02f4a6780a6299a529c05314a529a60298a68a41b0c4c186920b832243e272fc4871cbd4826245848d1491481e1f08606a40b167c30985c0991f0b84647520380a6150429e805ea403127c2508032a3ff059c80951fd8b5e222a8fdc05320121c348fcc261056d47de029800f111521be029857f0b0221ba8fac6c5088e112426851f380a607447fc85df088e45428f8c347144113c62788e16a3df1afc16351ed894e03fa8f5caf32191454e0299152a3d3097c8f3c16f066d479613182610571478e79c902b19ad4786029862b080e100c2888040a3bf014c5298650a3bb13cc27e850701fd476e0298331065e0c1c02f8a39083a14da8ecc053001e213a656c05305aa18246568604a3af362c35751d588de474e251853b159e14cc8e8c1631c3d473e8e684f70936129c06851cd814e03fa8e5c363061a0a0c3994de38332378a8e4c2971f3a2684175861f06f60c5c839898512a224542cf81e120260ac44f681c304121f0c3e08b571552295c55285c50be60b0c32e865f070e1dac562c6bb1589471e38f91c399462d8a3b3c67f0ece2df28e0c53d0a7146e61a3871ea2bf314425584a9112e1ba443551318d761ae42b08d4298a3242c51386eb1411242e37486ef140d1c2650f86e9144100960299133227a242c32c866d0e12294c33a816302da0094898830f06260adc321863f0502070c0ea90f505b60b9c108821b18a2457c8dc91b714421bbc50151b9940a1bbc51251b78d6e46b630e8c36a2bf283c4ff8a1317922662628c3390cda19641b28dc118a218145154c518d6e1cac595855518a2170c5078c8913313706029800d001e43c2628ca83116621b452b86bb0da227244fc8a81133d00960129133227a38d44ef890b22be19b44ea8c5100fa01e434d872d0e560a142c48dc10c22275c7a5c3e321f5370602980252266242c52986750cda27540b687090cb246b435b8c3718eb070c15b4c5180a60094899890b14a644f471a89df0cda27540b686750e12196435b8c510e5a1cac0cc8c2112d616c487a82b713b628ac63a4c5180a60094899890b14a615244e7913d1c6a277c8af866d13aa274c47a896502da19d4384867d0d321a4c61089d702e631444e885850e5e0da44dd82b31b8226447a591ada1ea276a7a5c6110d721adc5198d451912326c45983b30ab202dc5498a490bdd31464ea89d70c2205cc47a89650aae3d2c1b48c509e9727544eb861102e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4ce6291864f08ea1a8299bcc3113a14cae986873926554cd65a78faca66740ac37e5331859a0f2c9984b1b96360032420c4a910814cc616685cd0bae0cc4996c44526594cbe8cf889ea65b1b1c293930d0c9e19542a9805f0e4a0954559532ba27a154a420c011084a2102994c9ed090e27ea993d30d0aa54c9615b82b105ba0342991c8c911862d2c56e86cb0e322892986c16d02de0ada97fc2db05694b9e144872aa59b273c9698d449feb0b7415a42cd86620b340cc8523261e3fd451e90fd88ea003a7fac331059a148c98781991fea0eb430783710a7e0664394857f11ce00346108cf90b3a214c00986ed19b13fd62228b0b230625ac00742cda1fa0cc41f883ad07fa10041fd930d093a132429f83bd1fea0db499382cd06e24c3c03a92e726490b36166828906e12b8e435888b10a6225c00992e114850b3619c860f1be24c8c038827d21c24c3c03a8df30b3a14ac31c80b3059a087c0e192cd25c24bfc5715327832a064498d4ff586624c341de84c907f610041fe90fd07e20eb47fa53239be233e40068c2111164c7642992fb80261bb45214ff58a7e12747fa93230c6e4c742a0849d0e561b5c97d81ad06d604949878075020a4c9629580b2a64714fc24e873b0e564c76144836b032214ec3238a8d00e54c6e05980729feb183c1b483671fea18ac98e869926354c766f8931b99f2003461081170026214c98cc6ed262b167c66c4ff586ce0da43c986c70d32191c7fa530d97ce2c2c00884a910814bee472807294b327744e58a19144629644db52e39642275293fc00d18423cbc8fb522d863a2c4a87ec331088a0fc487281990a4615e4987800f1b7a2abc1e750e589464b42868c9dd1396286450f8e5d136d3fd60068841908214ea571ca0f1446336450e484182c606440a44331a5f621042e683311a3e2b8a198cf3f065e0cc4182922d00bd2b8e42085cd21c24bec19c860f1fea2b8c0cc93090c620efc43588970dd24c32571cff51082173487085d725f60ce43078aeb15124c7c03b886b112e3dcc31391f7022e004c33f8ae29feb210497d8ff50e524c742968b789feb4bec1b288410b9a43842eb83ad0c1e2bac54490e5113e01dc0198037083a2b3c7b988a123ee121c2c580b51eef454c15b4841a5f649fc24e88410e220cbc19883071eee017a420d0fd24fe4ba497d88411fea4c2419c860f077a214c03b886b112e4b8c31590d0a5c721ac44b86e900ee155498d50fda4fe4ba497d88411fea4c2424e83ad0e4e1ca42bf8a3d07e201c487d83fd022e1c2c429859f0672183c67c92e3111618dc009884f0cb6170443a91650eb243f2971ccf92632214a7fac84124fe4ba424e92fb00fa0d8c1ae931507fa0fc45f784cd239a2abc2c74841a4fe4ba497d8aeb151249145f2807510a601dc11a83070e2233e4420886b1fea19442d890d1a1a2045a7fac86b00ea01dc67c83390c1e19f49908ae323ed210697d8a8915d601d403b92e917ca0c1c3888cf9006e00cc1fe84fb248a0164018849d0a660ce430783611746191c3958ff510ea2a0c3ac88b30d9a222c31b86d71266213c0d6884121f93fd6307902f1fe949fe97d833917ce4b648bb90e5262a4c74394927f08ea003c99192e30caa0c1438853238aaa183c03b88970dd24c2c990c62b0d414c7632786530d8a0c2c29c5315851228f403a50e58a6614dc36290e4a5f74c541e592faa62b4bec2e690e1075a183c98a819912d618c49908cf9263a1c2a990c199001a003c610855506721bb49859313801a47dc007889f0af64c4a98ad2fb0b9a43841d6860f15d60ff41f88631263e37fc01984fb262937fe2558dff00194c7e0c88073095614d298ac89f11164c4e8cf88a0a6032bac44f807724da121c2eb85cd075a183c7b99300a5f74c4c974931525f61c2c98b931d8e4e0dc297dd31526264ba497d8370a63735c48fb52fba62a4c4c974849d14a233e498992e9262a1274528800f001a214c038803721f6045c2cf8dbd159e0eb41fe931911164bec1b55319801e003430786cb115a2d5c81785c0a62f127429a92d707fa133298ad313093a0a2451e807507fa032426652ed941e289451192ed142d4c4e5f392d9261e2484978853312d611d48c1805d232124865f38921001e14e41e786c5262301748b5530f851238ac8c8530d90d615546b8888aa617222c6b8886aa61300342369177895645da983c9d70cfe27627ccc9bf1f3226aa788cf1111d14c1696989d118ae2642981c485095212ac44f93019a8a222a97fcbdb25bd4bf603e836aa5f7133455691650192040297cc0c900e94b964ea8a1313324b9470952f785ce0aca97ac03300454bce2bf853325e312a425580769243003c0068921079d4b5e05492d6a5df12a42558074a5db344450e52eb80b6017419b52e9833206445f252e7859a33c2972ce8f1e714b8e3628711060e14e2970c9530de2277296fc71b0e324b0c33f92c4a5bb402438852db8eb23eb296cc199032214da96bc15f029142ee23690ba8b17162c36552d593d2121c4fb52d393a2121c4e752d187fa0fc427952cf8afe14da966ca2515a6284a965c2e905614b26513856113f54b1e2b089f2a58b15844fa52c3944215844fb52c19d1e3eb295fc9fd188e27ba95ec56113f14aee15882b705ce034295ccfad256f1d6443a52b58662) (q (ReplayFast.packedGroup 6 0x175c9935385964227629c1c6c709564c92398c6b70dda269c4eb89d9154e26ea119c73104661ce43855381862e4df605a82b6a6f7277c5ec8a26a51712ac9455377815a00ca735ce6b13bd4dae1a089d6a647065c99152bda57a2892991c18f0a6d3b9677289eea17b351c99b89dc846704343138232a15b351c9ad87189bfb108c85e4233821a0f2c31a8731215a0eb4307833126024ddc2518233084637f2119c731021a0f2430783ad215a0f2c31a833126024ddc9be93230bae173415882b705de032c060805f26d608cc9bd537985b60ac2856c731021a0eb430783fd07e20f2c313937926ee289495e90aca64704343139322a6ff2f644ef53238e6204342e683ad0c1e0f2c6349322a6fb128c9a9857d0a694dee32880750d414de62519350a6474ddc4ed8a23142e289450e86ed068219fc9918c82a6ef1b2c4568ae726ee4afa856d37713b627e44f590ad1c254dde97086d311562b7496f834113ba491c4e8537593ea315c4cd4731821a1cc438883c920114dce4c98e9b13511ee63dc89b0a6c704e402f47318e6216049b1536d801a04f49b2805ea6d747dc9aecc2117b233e2398c10d07961cc2989c9d1137e0cec7cc4731859a0eb43078731090a12ac85c92ef23ee351444f4731821a1cec52882cd075a183c39687310d364c4a980c9db136a285c50e8fff13911cc6528935d059a1cc434d800d26014d762bd92d0a6b312ac039534b95a6170432f9275a4ea072a9a2c33b138d4c6619d89bca6230a5c4d7410da6b20432982c6c522d528f614f89c8821b28f452c810d1e92107496e4e1f81c229ba6a1c48718f30a7c6a14ac7a60a26ea086ca3d14b20b343078ac707fa10041f8810d169b4d743884921814e00ca086ca59075a0f3c5f3805b0a6614e49908e1f0aaa4c64093857f0af6248434d8653268a1c441158317035a047408689db13f227ac4e4899f090e0cec5a6410d8d9622d445b87590eb622ac5d488ad0fd22d5c0869305053e0cec17d410d938e27144e1898f021a4812563ca3d14b20b346fa9311262e0ff41f88ac724f2163a571c2ef11c128f69ac8a3c8507193c1418654947b0b341d6860f15c618bc9a58555147a4bb463c81970d96343c9b54c7995c618bc1fe83f1269628f498c8c791706163c03e84230ca643fc11c8255056e13249904c7995c618bc9a58a3d18f24bb29b5c8ad11564dac5ab8add26da4dc69b7867f138e256c4ec536f93ae256c4e2536b915a22ac5ab8add26da4b8438b4c798c5e15e495783fd07e24c642aa83ad0c1e4d5c26692030a4608cc71586550cfa1674366936b115a2d5c63c52af801a4aba9b6ca131f0631e29b5d2e119e54abe67c8117255e49f298ccb0b079e2f9c02d805d0a723d2470f84f91706163c329807d047128f6571862f075a183c51e9318a09b2a647084a3d95c618bc30782cd07fa4d2c1f883fb1be228f42c0904ca4271a6c7154e11801a3842826c3ad209a133406486cb115a2d5c03a8e1199f2045c42980130cb6481251ec58116160f3c5f3805b0a72384451e869b0ca61cec909534b95c618bc9b192ed1b2e0ff4307934b209b132490181cf25fe41329a5d34b09994da603c86a0a09b073c15b82b5062e0b9c36688ad161e4d9c4ee89cb13420cec82653678e021bf43768e2487530ea452153658d3608cc328531993b6283c5118a17263228729b1c2cd24c92b8e166863907e24c445719279a4f236ba571c6390b622a3457152798b6237d463385810e4643ec328827f01152b1e2d88df509e62b1c2be8dbd24f2194430682330a414c462d89310a6c3073c158535f938634444e3421b8566086c15b535d878e40229adc34713754d66362849d26230f3c5f39310a6af13e40538e18a6ab065c059425b84b2096c15b5353828601ca9a8c4f9269f03ec01953218a664c8429c534d84aa0ada9a5c535262e02a4039534983560c7419d8d68a68f4b5c15b534597ce2484329853904fe387c16c53418676272a895c2d905a20b74895533f80660b4a995c35113794c860c992d68e43328c390510b93ba0d444e54189824a23940c4812097370d044ee4a598a7e2c2a51ec00d02910cc64ee89cb06762962166c2cd147a4cac19885cd0bae3dca198c331088a4cac16683ad0c1e0fc41e7849d0a82132429f920308020fec31b862b046a442c5cd852b2573454c1894b9b8ca60a249908475173601da885c33906c60d946f881ad022e00346de8cf923b2004c429910b0cb6167c2e092b922514cae1668a3d265543f6140827d04c928f61cf839b095219548708a3d061614ec0cc90fca67708d432a532b859a0cc49959203267e4cec9a085cd0c524cf29a0c3312656111499d84c9059a0eb4307862f268131e65098a2118f2289a9a1c6e914854cee99583cb2656127499d5341a406454c7bb81c304a60c4c0a38853111621642cf8ad2a67f0cc499582cd0a820d940d68361240613241fe844507e210046f78f7704a6097c0e782b306260bbc083910a9be315fc34c8df0a67729cc31c4def8af637ba995c33116161734313932b26754cf687082350ca2195421186a0a6772c2c5bc84ab0a4e438432780770d414cc60ca8dbca65b1ce4004532b86622c2c2eb85cd265943962bd90e4859b0b342e685d71ee64cc416685d70662111499d849d26554cee16685cd0d8d) (ReplayFast.packedGroup 6 0xa4e1498cae997b183c1d68cbd02194f5e0d48596a7ab094c0ea50cba1ae432a9e9d06d0df94f361da86650b814dee0d4859a89af117426b839107ad03ee07d83db006d494602e9250a61703248454bffa6164dea184c5d317fe19b4184537b83a628e479f530b84be19b42d69009083a45aa90acd47139d0c2618485ad1fc317840e98a3922d63cfc20e900897ff2ffc9858a250c1e4dea5ffc5d3279a3f84985921513b6288c50e89b527a623743ac831d17fd4f4e90a930b13b6285c9c48a1ca7a3035c537526f863a49ba9e6d215142e287433f930b13b6288c2e989c9149e235458793d103a216b49e685e0a7a34854985930114454cde2868a349fc30b6c0e885ad1fc2178290ad3372616183c90a86ca81db03b401953cf8bc20ad42d7939ea42b4b842d68c6911562b7490a8e130e2a4b7a9e6c65919ad4cde98589dd0c1e1b2c4eb89d90cfe22ac56e85ad18d24cda2eac5d50cde45429e5c67f13894f262d285ec946b127451a53c789fa0fd427b53c5a47a1b1a9dbc49d276d4f0e8a186c6a76f033c9db53c1827a14d280bc5a7202d3dfe0ef8f7e8ba7174c086530b8c1e0c242ea866f203204fc8a9930d06264efc322855522ee14e4254830f0672457c98553bf8a6e191418953bda7621c243748a19139619fc8dc53b18e361c5c1fe867f07f54c0e9818a248a63480c5f24309821a0c242d685e10a5b2e440e98a388613043430785ad0a6214b49de886b09564ec485d830921c2066493e53bd89524eea298c53121760c24870819923ed14c629893a1895249e6255888a8a634eec9d8888a8a5b16b43078b79095212ac91e93a100261b2c20e85310cfe22ac8a98add061e0ce48af8718861342ec99184250a5a148c20e830924f14ec60a393b3151214ec99e90e1083a108c02f93b100194eee21283ab0c9e11cc99153b997721c629dbd20309a14ed61ed83aaa767051c5449001061e14ec901816f0876154a9d8c195276147de00691f6a76305b405953afa1c237129d4c53d1eed4d5680092029c67017471947cb8e8a1f2a8fed1fd264f1b1c254888aa30712a400781450a750b361de8d96821b04341669355088a0f3c25491830d8d0b3616683bf264d17361a08e6a859b4d5422282cd0b9a017c09f816f061d17362e69355059a4ea2997d1f7265e49b29d6c9a903c226f29d5d34113b94ea699d852b20014e9e01b803309f504361de810ca74b2a549c35347967e311a882d105268d4d56086839f073633ba984c33b13a94c0e1a389c89bfb2ebc4e14cef89523d246fe8283001d21662978cee86130c242978555062a08d411b805f02d621649aa930890b3222c42c801310d6225c33f93a4a4f34c8c297830e86130c2429c51f1865e1c426d8c47108ea18321fed1f1138d0fee1a389c4821b043416683fb07fa1114264920314b3454c6d88f7687fb0ff41fd849d099a033c08682cd14b129de70c895694b30f1c8a98ddd00bd0fee08682cd14b20fec5854a5987fa04341668a5922ee2e441d6860f26060fc493c862b18fa37bc44f885910a6004c44b88a10b3e196c53b8c46a4f34c0c08682cd14b245dc5c892791116214c0098897268621aa93cd3a707e20b3493c53a7a60604345c882cd14b245dc1d6860f111601d403b807320994c0e31883ad0c1e4c0c5bc53a58dd233ca9d0c0772647193c14186a0a60b14dc184c3090ca90fee2eb83c922a60fea52cc43917ce454c2eb83fb861a0c3c7bb82350a9d04361fd932714b20434388900908720ccc38586d70c6e4c1499088e087f7043431583faa1cb14843284f75a646040256ac07d15a931f603a807700e64aba1fdc3fb021a4394993863707fa1cdc5af8f73270a12741d6860f18fa4e847ba53859432284450f89b713964b9633f887c9eeb3dcc7ba8c7d9ee64b8470788d5161e1cdc5e08c7d0b3a4b9466c93849eeb4b149618f75274734444ea53a18aaa4b427b9cf73144d07de0fb82d0a73f2484011539d93be286c51089b91cba27329c1c67f0be934161418dfd1a093dce4ef8a1b144226e47ff89cc98fb2a349c143fb821a31f431583fa98fb043439a88390e161c345858a3904be17347b943fba64e0b3408690e507fa18dc1fd89dd1422286450f89b718fa13249cb939593964e1c98ac33b0fbe20048e44c7d893a1334064889687f718dc1d6860f272a0fec26493971eea285450589b1138a196c63e4f75a62a26cc4e393871eea2c8298ac6ed262a4e6e4d793999ffe270a9cbc2df11c14e5630789d5134e275c4ec8e250b3e17045ab8891197e19f439686d711ca21321fdc63707f60fc41fe849d099a37c40648921109e01d4039885900262c8c7ff913aa7270cec4e2539194ae4e1a9c1c84f109a004c44e88591ffe225a872c10d264e2c2c1e78be70c6e4392996c4870f354396975805d21ca1b1499090f4a1cb017436384ab03aa4392993c63102194b3618e8e5d1379439602d92eb04670adc15882eb01a10436993932d021a08cc993853f0c6a189c2a28a390bae17341d6860f21ca4b344ed8a17136a27ac4fc939113920ccc9c15391a70e32d43ee52cd8a8a28e429f92cd0d960ccc9c182b7016a22b44558ae714ae12e44f389a9270e26f29c7c73b18cd4e364a986fca7172c845db8d46a71319fc6a35327846604341e59326a70f078453e5327888a))) (q (q (ReplayFast.packedGroup 6 0x1cac8ea82890cfa0ce43078699263a0da43659415115a22cca268b0f15261d54a09948316c6167c37685ed12ca27444dd83d528a70f4c54b51d58512128ca2993c7154247546de518d853e4632a42ca6704aa0cdaa26c8ad11562c3c52b944d29071be437e831d1c495206094865f186e090c358547f9842335c817c00d205e214aa3eca151416275ca3dc65b19ad51e696a9463138d29e620e8a78a8ef22cc519531d801e003498e8c20a8eb016c2248c42a8cb519450b547386ca51c603993b389564ecaa37c161066d51b64e793ad1c5a26f2a35cbe52116064496b54698b5a4384a33c65121fe1782184c423061151969c389c89dbb0c743768b0f0fd2335c17e86591db9518e14f8848a8c3038c537545f801e214aa2ec67d249d4d562929354a8b717cc1608780a8b3079c161545793e6270ca288998a8ab0da467c54538af606549e35451835623aa98bd317289f127429a92d709a133be2da842519dd35ae36281471ad645e2a22c00f28894ede02c93b6a89b1aec37682c5137551160069444a89722ac52b82c8a89315ec39548c1895223024bfc97f13f5511e2c0931ea88b504444b54438ed62b1469f544186ca50fe007800d113d50f60778032a877144c20252118e4e484429d426b9526354c3418b6304d61ac27c6c6830d463e3452254398a7e1274387870b065a4024223843d28574c84845541f94a615149faca690e1d4fc61a28d3ea753118c24184690c9d4d0e11a9178a553150c910870ca4c7051c03b51e58a861c2a89ec5612371439e2cf8c369bd304fc6f4909680df31140374fe99fd21c42828c32d17223fa697b8d838196294a622c73917bf44f4899479fa1260f4c52482c6861322ec922406f80de28841848a13144e196c50d859f25da18e4101860f17be268c0d58c29254e22b445988ab116a22dc0e18b57161e2a4c5d48b530eb232f466b89df0f3e27f462289ef14861ae455e8d83016a4ea48454d8392aa2624101811511d6414401e89cd0eba4de43b9831705220e0a622cc29115a2d5c58781ab0cb622dc3ac90e711562ea452b88b31526354c573859f254e070c4aa89191312080c2438c45279a12cc55e909916ca02d418b856305723fa416d89cc8f3f30a44568b57161e06ac32d88b70eb2439c45a875b16a622cc6a9859f1232262428a84d509461e7c4f784ff099e02d408a909927e600f41928f908f3f196c62293cd16ca2fcc3b58c1d0f3e1d842bb803d25512f7e03783091426286c2cf8a2714424bb431c860f05ce2f7c36592a7115a070c5ab8ae7161e32f499b89ef1dca12cc84c80b524c52f7e3078d8317bd44968f292029b07196c50d859f16ae2b9c5878b3d197a070c7d089ef21321be418b86b915220ae267fcc5713992e1e24e942d019a4cdca15920289eb12a4255912480df0c2497686390c1e01bc27a8a0d1416284433f86e919e619fc508894112ea241436588ad116622ac5878d5315ba466c704834927d22aae3308d1889eb183c27a8a1514321b2c32d8cfe89eb183c3658b87143e19fc2cf88ad116622ac5ab8a9315ba32f44528b7d286e4cdc1e881d709ea1554555871e89eb1274922805d28320ca411a93f705b60c4c8bc819101fe4ef496484ff09e92e1e30786cb1a222524486897d0b3e183c45693f116ae322465e9337133901be18492ed0c7201bc50a8a0b26862862037c60f00de24144ba8941141a284433f86e9146622b445988ab161e354c56e8d192336382438b866106924fa2037c60f28664fd450f86cb0cfe22b445988ab15ce354c5498add175222945be81d7170e01bc96480d3277a1c7c16d8d82970f075c50f867f193e26144a8891509aa2aac38f8719170e159c35c84b31a8a0ecc1eb8819103a205c3a7829103ca1ac43a0865f01722fca555c339068e2aac4e553f59a221ba44be890d12921b2c45688ab27e22b745c58b57159a2c3c2cf87170e3619fc345897d143e507c9fa5437943e4e244ee416782ca059c159543593222c844d0543393d234444f6543193ee34444fd542f891a02f2a16c50d22c950ae8f2810ca5473ac4951873ca7db0f445bf482b97e61d0c3b9882b03464fb2a14c41d22a5509e140830e988714cc6218536846308c41865425890e26f2a11ca390a4a0cbc11a8312a84306ac05e541f8cce30dc1248dcca83b42dc2ca427196c609c438c541b893a132aa0cc32926c10c7e333831f1b99505e67f86caa4e716d493954158d9622b458792e2a8272c844eb541196422132a07c41d02da017a7dcd3b31f720032a06d097083a1952a05d11b00bd425e84b805e84cb073c1325409846a28e2a03cb7f156e0f5aa02c4a3028e4ecc58e83150afa08dc00650cb8692432aa01c68907aa17b2a00c35f06ba47da922d20324894ed62da842527694fde8a993f6a7ff02140438380a7fb0e048a9833927ed4fee00691d8a7f311442f652b5a7ee48dc95a53f7861e0c3409f93e4a7eb2c3c9f090caa7e722d43ad88ad16ae06ac2fc859b086248129f8c8ad116622ac58793e115262b7468c8d610cce4fa29f7c667064637329f6c47f0b3523062da88c0a7d70224042859aa7d31ba42b28567148a435c3a153e783be1a2c5b153e5846a017a9f1c8ad161e435a9f0cb0f0cca34629efc02f005a17ca9eeca3924854f6e34593d986921c62657c41d0895) (ReplayFast.packedGroup 6 0x1fc28284f307b60f7c9e392d123a21b1c051874903fa2484323864d06da0a2c12d829ca74b4e9465453999b7a2ab243bc8771951475e8eb86f8a72b244c5568feb032a43841b8420b80fe18dc1058a11143e277403f89b7272a474425584a9112d082e03f8637041547f6006945e841747f403f860f273223d44b289d913a2269c4e789df25a624c44ea8e250b3e521c4dd81e1052e524c3f287df19422cf465481c50cfa52441058732a9270a5c400889311922ff465f8d952132406c3418325110552462cf86f919b23a8c46488cb119e0ecc1518bab194209ac3ac8741157a2ff45225487a3a24e8625584a910994e6603f93a1141a26bc9cc91d1095612a442953a18dda01fc307859f27424b349d1865b063a335c68388c9119a233c3f287df0eb61d645d99415a79a4c4c78ec59f0fca17041d98ca127be121c3d6829f054e0a944b089a5120e1d0414b8ebd03523c741bf53a39366271ca3c87dd270d4b364f492cd13514e8603f82df23a212a425588a1274212a425586ed0026520c46487e51aa22cf49a98c38a74312a4255889ea6a7070c05a82b4a3fb01fc31b91e5274627628f2c713265647948fe532ba3a212ac2548c7ca3cb1c4ca1894331a2224344be92c323ca271a79cc9ab137e265479c931d969e4e1a0c4c0cd05d6143c0c452fd901a1f428fed2c71f6147967d9895a9f873f0c4d551d185be4e5c36380230b6a24826b6d32b139d20f641e8c38843b19dc8f240a38a66474429d407f814601fc10e84ab23f908765bc80a380fe4e84051807f043a01bc34d869923ee285c507859f0c72276c5ef922b0a7e1c0c98b89eb293604346b689c9084a4ed4530829f067614ec75f822b024e1fac181522b95d64d4c29a4d6d8d761ae40378bdf021a1a6434d874913f247dc33e8a1713022534488860f262e526c4e4838511820cec1e885ed1aee22042af8d6c814701fc10e806f0d361a648fb8a17141e167c4ed8a1d0c1e288c376865b19ae0c7446488c31a0e1f943f38b3d0b82523c051421d80fe4e84037821d0a661074a0a853514a22bac03f922b25fa294c09e888aa5fb4d4c9b691f6a457505420e864125b90876a0a806f0c72524c10e47ed8766311a10ec06f245618e498e821c8f970a7c376831d19ae0cec3f640a3929a24444e4829f06760bfc17e87ad036a08fc1c580a30f953afe75f89f89a0f0a443418d06a577276462489a6a2c328544e39387136543f60e892fea08326ec4e8945113213f864e792d30965398e4f3893512d2278469f89bc8c7b01ec97e441f86ce1cca1a6c07b0022107c0a4853a80ff0d3403f86390cda16b42e98fe08a4f097c0b0805e843f275c4ec89a7052e410203fc34d00fe174c33685ad03a2178203fc06f21fa1a6c34c834d00fe12a4255821f00e6370438892dd066a09a620e8c42843f127425586c51472151429386750caa43fc12a92ba80ff43f41a6807f0a66107431e92dc80ff01bc87e869b0d320d34307853f147208ec33a810d17be4c5c19981cf04d21d2436588ad0fd201fc10f86c1053e0adc8b689bc843f524410f842514c214ec1159486843f526c006811724da214c8b0889e80ff183c36588ab1752295c4598a930d761adc03786990d3604343a48201039e19f43078e632936230453083d107f201fc2f6821f13ea27141738c231335526e363932f8c8e387a731c6bb0d721adc006800f022e50ec997926d2276214c44f8251002a17bc16283b3157a2a5a3a4d3c7293603e46de42698cfa275447a893113ae27644b289cf1cc630844dd86cb02e622b445988b525562b9c549875b03ce07a42f68efb08f611742c9417586f60df413481750e91526e9da8033278d43f61a690fd0d8a12a4255949521e2526696e9497883a193aa4ac6c51472149c45d50fd80de0d3491590fd29272f7c98b873314a20d9c1b480711b7a2bc2a48d35d26320cec4e289c322c226faa1dc33b22754d764ea89d7139e27448b0c59f1cbd43f698e821d0a6a2bac299841d25ba294c09e90f0843b2f7c0378a390a861c0c38381cf021a43f403d848322c2230403982b70562030410e943aa1fb073c39990fd06d54c765ef92d1276a4f1c6d08e51006602b463485350a76190451c8707039e43f298bca390e0e4ace0e79378a457127429f8535262e2bac9a94e1fa6a614ea6fbc6991bed1cc6289922a869b505433e873114324c7431a89b70c1e1b2c4598a931f2a22ac52b806f0d321a6c67c817313ba261448a948d13f6523c4e5829f03c23cd416385f5069a387a398d31d0c6a5054037869b0d3216b433e85d30c1e1b2c4568b0f26ba523c39892b30bc243fc5309359a6b21b1aa47c36924c952362d68c68a083269c82089baa917480ca44c1d31d71521e0938302a8cf16b4a33536da6da01d2a40c5412406406475c82530ca1513621188baa63b1cec037860f263a287c48a8951130a286450889dd0b3e51344f686cb116622ac45b8d5315262ea4395867d193e2d8c2f6869928aa272c14f8dab03d247544fd848707aa0f4c54b8ec30ac6520452251d5a3aa1cbaa26d31d13ba1cec037860f282a19f434c945513961b2c50c8a110b3e26144a889150c1e22cc4558a9314ae17b41e8944d13f60f541e9918ca8ab1cbc1449454a89b13fc6f754158f2601ba47fc42311fd4c76037873b0e5e)) (q (ReplayFast.packedGroup 6 0x2b34397872b05120dac5bc84ab095201caa37c9e1137a264c7989415969e308a9e3c2df0dbd308e14f8c22a34b0f4423c8402959b2b344ee8a19143e469416f82e905d6272c4db89a106764c7698e8faca34b2b3450889ed13ba01fc37185111342527c7c891a513953e4619d829f143206ac50f8985122a27ec2438a8101ba1f743f187df15ce2d4c4008e45022647241be906f167700f418c8f90959b2cec16f82e905d6505456693c6a82b275ca3e899b138a30be46787591b9d2b3659d82df05d20bac8a4807f159a128c6cb8da51d8d2b366178acd13223a8c4dd4acd8b3e30bc376948327460c7446488cb119a233c32d86110fca1f7c3ad875904d62b34a0a4c2fa93a279a59dc07f0dc62cec28892e3119e1d644648d5113ca27544cc8dcf1386149c65889f309ea529461c4b3b80fe1b8c288807f167651bc4eb8a1528fa266c376865b063a233c3ac8dcf138a32c429389f509ea30bca52c535016a38cc8f382b2a8df2cec03f94a5132232c475189bb234b13d4a378527223714ec719843b23ce446c2a94ea3a5a627440d589d90c223894498896511ea037475186bb294e4d9c80d8325234a21842cd859508f611f42b18bf311063fc413587e0a34b274406e92d312ca23d42cf87e51aa21f7c5d585c11fc20b1c1628c5721d64692a53c9d101ba4b4c4b288f50b3e232446687e51aa21f7c5d5875b0b823f8416382c51786315c8d2c3b3016e4692751c0dd035618442cf948319b23a8c46483b305460a8440d87412922044c3af82970079529603f8cb116761bb4a4188c91aa21f94a5286c128d60a7c29384b3016a0ad40e1825f167a479c4e384f50a69529659d86ed2906233c3ac88c90fca167c3d6848525aa121c59e89950386373c4df946f01024b2c71991e69677273c4f389e913261bb418e865b0df6232446787e50eb22cf49b981c3294a4de497f8b3b25d60314255855328dd529698c8f30a9470a7c8039386a94350cc4f24527a9160acc15a92eb0a4d527e03f8cb0a8df14d4a4582b505664e5c0e7946ea91702a40af80d08a531424294546b8d82515654882b2a79f43fc32a4be597ca273a6a1cd4313412f964f689ef13c2082e2b08fb080ff01fc10581fd093a20e429f86d5099a2f94265815f14a60432937ce1f0d8a195236dc6db080907f60fe820b00fe471e39a8bde83fb01fc31881fc9f8f3bf410e900885173f1c25841fd80fe18dc93791c70c1e0a2c4eb89e71436282c4e289b10de20a7c1a881fd143625e44a2890913ea4b1496f848711ae236c6a887c517561eb43ad8e451de2315c2d085a301c21d043af82971d7a00ec00d820ea4df01fc50a86370515471e03f863700fe173c1055193995e4b723a4c8d70fca2a92145c07f0416183c0fe828b0b9e1d244ef908193aa269c97289ba8e93183c73b8e8d0e923f0c33f8d0910fa26fa7e1c297123225544e6939d270e0c6418d87e10fbe354c135880124623652684c67f0ac2342273bc9b9135e3f0c4d286f10cfe351c2cf8e768e933a343a489fd25ca26fa746ca13258e270c3788e8c8e93183c2cf865f0cba1d240f093871cba0cec3ee87e10fc61f7c18d8b5715261d6c4008bb316fa4f7c6818ca927fe1d0c22f8f8c8e93167c4e689bd11e2258449686f10cfe0d046a38561090e471c6bb88d711b6076c1e98bab0f5a1d6c778809d1d7a29722e7d1d10d8a12ac25490f127290a2e4ec8a21121a25244be89e925aa26cc50692c313ee1bc42cf8e132746235c46d91d10fca35445d587ad0eb61b147228ef109be027475e939507a61964483420b8516082c2d693c485170a2c2e7807f0416275c50c8637142a282c32d86ed0c1e26c49378cd70cfa233c39587330eb21b5c19c8fad170e266a2e7c5cf0ba6420414545cf8b9e0a2e03f863100fe18dc105828b0e9201fc4f389f5090e286450a8a0b0cb6275c37686f91192354425980b5119e1d644d8939719562712145c07f0c62082c4eb8a1b051627141a88a190dda01fca3e88c315ba4b7c31b81fc8517082c03f92d1051628644f389d70dda51f446488c317562b748c9428b80fe4b4414581fca327286c4fa92df1de20ce48c9539ba7361caa9e3d14514194e6e34c9454a6d3287c33f8a26a4a3283433f8a129eeb01ec9b445cb889219ea105c07f041612742e585d324a23dd42e585d32916082a928c20b0b96174c840d3b70ba640649e34f75899651ac36a872e8b970a2c2e5820b00fe3dd43a4860f24a20eb408683c7077a100432c867b04c609840c48ccb1142214c4278867109a22742cf85c101ba0a7c0f0908110d9494624e850b266e132c26780410a7a03244a790f2a28b4e6c4ea50f3806e01dc8794f758416173e2e7810d078e0ef433d826304c2332c63e45cf80fe142c24e84cf0192253c63e45cb8416127403f82df293e174c31993b70b964944901805f228a4c2c265850f004600cc20c8f748b97173c2e593cea93f01fc105849d0c6e4742a4ed2cd139d4bd636384ab09524bd2a4dc0d30045082e03f86310415521e08280b2a78f16b42f081d322d6108c9e3945fa5de1b1a9e3c6a128cd4b462d6863305be1b1c2ea84ab0952244c12dc0331559082e105825b0e9301fc31b84a300fe14149e384f307b6383436b829d9242238212dc07f0c6e096a145c63700fd096e10581fd8946) (ReplayFast.packedGroup 6 0x210c818cae7161e2124641946a9f23121c3768b21119223346a88bab0f5a1d6c5928c4718723edc7b782a7054a3af42ca873d0356350e3c180bc97f7350c4fd898512a233e450f89cb090e099c6bf8bfb136d35fe30c8297270e1f843f187df163e2a4c4068801157a22a45fe8d7e97f727ec50f8637168a14444d08bfb1f2228426a1c6ed20624e8c6a189bf1e3b3ffc4d54d438dda4e8c6a182eb1ef24514308865b29060c7466c88c9119a233c683801d076a1d6c3ac8f1ca06340c44df897f168a233c28887591b9e2652818cb450a22350e6a1898f20622c826a1c4870dda0a7c3c088c31641082e10589fb144e350c4e5420b8dda082ca5a8487298e3ec44e654c7853e4bf462b54c59b7a2f2c55654c38a4e1554a618ad513de384c46b8b69298a2794a6382df18c23fac59181fb03a2069aa63c7df295251f2a62cad516d227a44f783410aaa1d9ca6281d71fd553164f7834113d215543b385b7183236e49d654c3a986471c4f648778c2221dc65f54c3a9862794966d2cd05be2de47bc84f4a987149c2c0857f287e16dc966836725de530692f91d0a59b51bc96694bf8a222d12a5ec13d02e152ee31b86dca97319b477390ff0ca133fe67f89a29b73144401f86371c4e163c0cb818d1b7151a63369468a96f0bb46ce515b8c6e456aa5acfb113f952ce24883d3108952be575888b095648aaa53c7930d3647da22dc48908b5432e32d90ca920f185448352df8e264b7a917c2f1245d39263778e4889eb128c27a511586ce445298dc5b526354a5e1739296a9271224a5354498d2651242d88c6716e21cac2c280710c1a022c140865721c210f488b52b1858a038c07092b0a1d31854874445b8032116a865c61f29253bbe37490ca82533bbc0944907a26a241a731c8f91cc538460078e109bd337a402f4fb9828e3ee289cc0872271348689a8d20a4df298493750f3806243ca810c61f20413c1e1ea8f069c0744d47014d078c22341a135c61104d54abe00792aea3f701748fd4d618c2635820f2c5a703c940be007902ea90316b4a4053e78c2a4f9a52cc05d14b14c7e0cc931ea6371b1498d528b89524a2a582c6ef16094a5e24d9296a54f187495354a78dd6147a8e9c57b23a54076178901ca76b12a49da484190822baa5f7c4a117dd41ae24d906aa16b16ac85a529989aa4a628e0c49d2381173617885cca83714fca0d52e18e264b82884c39b2211014e1318052a8a71d0c5f98a4503ca1cf277dc65f000228cc45b8759116a1d6c4558ba91166354c4568ae71e26158c7c68efb067a0a4435993a18b220e02601c2430496300c2c886b4a6eb0cfc0d18d68a0fb11ec2c94fe5810a021c1c14db38ac641920f2c68303ca17ba5e1c6831d6a17ba3bcc6811489104e406877909be157c20945cf8b3e41f4614452780fe149c2e794b10946141427b86e3014645242318be70819173e03f8b8f00fe149ca5894af27421b245e185cf1832275c4e892d3132226ec33f85611b6646e260cc6f10b9a2be496f89e713ea4b144e288d7090e2eac9ba45cf80fe149ca588bdf2742173a57cc67f0de2351c46b88d911ba1f7c6508d530eb251f47f288fd12da24e44df8af913e6529c14f8dab193e167c18c831b18321eb27f2c67f28a52f0e4ec890d129228544f492d513ee26749618a0d0de2167c0d58e1311ae236c6a88bab0f5a1d6c72284df054a0a9c2cc8bc307a61d047f254af80fe149ca588b8f295d52c62d6866d17fe1772a57d3a11346149c5ef8a211dca27bc4fe8a131676173e16f84f50b9e1b1c98b853308c62f9c3209192967706ac4c4891913be39ac4e68c2301ba1f743f187df15ce2d4c4008e45022641bc1be8fad1675379e3828de720113a0e96a89f7133a4b0c74154ada6ea2712a53cc35132951f64f08993184626f2a29cd4711b61d6c46b8ca11756121c2b08ef121da399c2ca84df165e11ec0d5899b131e2664308945316c503ee28284f701f613ca746ce8d135d4e868e385269f4b1e8c09a4db59b6a2782293c5270946529a79cc1d126f130962498c249b4b15847d24d418c322b360f08d411951149e79c89dd143227b44fd84871b4a289c9648b9b1c26235c3ef8bab09be0f4c1ea85272742272a293c52715994e864c28951122a0a7c69f4bfb867606ac06e8c230fc61f7c5a9880102263eb41c08039136e0a345fd4da59e722b3403f89fb13da2774a3e89cb1b4a4e84a55d4a913414e8624381ab01ba308c3ee87e315ce2d4c4068c470226138c1d6803918813ce679c941311921f7c4fa89d7159a51f44e28c232952266a8ecc6831489446e14193ce9e732b3403f91d912a64e8479c89df2236149e16f8c610a4d446e4e8856125a652ac7074f3980fe2e3c79c82df0a4f13d4293911b0a693ce603f8acd23b24e844a987370dbe0ba47b983411e724b7c24394ab8b5a430a9d0cb8f13de27844a989cf06822dd446d875b0ac231bc4c9420b932a082c4d151d9a3b24e82a54c2eb1ef14e869d094a796f22b328eccacd23b251f616f8f7909ea2de28eccacd00fe476445e8da5229211ca6d2cda50d8a2f34241846928f911ce205840d200a11cca3ec63d0e654766566947d00fe1b645bc86c5095612a48f9807700ea004c03993c3063a39748ec54a58b5e176aa4fc171031606baa4ec2ed1ef151be98c946ea8fb)))) (q (q (q (ReplayFast.packedGroup 6 0x28744a6898112222e0c01f80b50e7d09a638882af04d208a403c91068e7f121c259883515ce2aa45d4885f1d86137c55e8ebd1b66164c07083d107a611e423e9453080e197c1d6873e8d87082c4f58b69144628ac4fc88af0aaa1b0c5ad82dd05b60f3e020820b0a2607f450789f913d630645758ceb07da01ec23584651886103402d83ce98332f7c02085450e061c1c6ac82b7264a522c2558f510a76108c60c4d5983864f549968a61075a33ac806840c96b7082c4f589f90aaa1b0c577ca9111c22bbca5792d704d214d43888d8309e92bbe5ef87030e0e0ac49ea8a61273d2a465ef93171c751b0e2aa848713b6272414f87d10d862bbc5ad9465184626d44cf82e715222e0e5ef82b30e0e36e2457c20b13d6276c5b48a231456283c50e8a17129a260448889f9170627245ef88af12971c9c2bf886f24be18e414e82dd0a26010460c8f510d8e252c9454c198b6a462c675429da4be0b4c14e92ef197522be1058a1713b627ac5b48a23145627e44888981129a28745078b831392121c0fe8c1905ba0b6c4cf8513008206ac45782a7054a121c7028595188e21841d68bab1ab21022457c7d1108a1d6c1e888ae983327244f58df1183109a619a8269201138ee5758db9295e4b5c93c85349b7336e41594df193b60a941538bdf129a24444f58e0528d61c1c6f84e05890e20d45738ba910be3b0c26f8db30b2a0f4c0d58e6c9be351ac6dcc33520121074a578c429833121c3e88845101a1d6c1e88ec301a60b54169828506d22f2c77f8df097f73af4a1085949707121c14f87d10efe52cc4228aef101a1d6c5418a9307aa39147618ebd01c6038454b945316c6197c3418aa5038e29ba5b4c20b13d6276c4fc8487142e25344c089110dee1bb47c88b210aaa157c2b188c91aa23afc6238c39054e0a9414f89c916d2283c5bc92f1291e529a5b4cb21119a1d6c4648d5111860c743768e4507664a8c3a0878310522914683847f0b3606ac0d480bc9677078406e875684433544259420b8a4e155428a820b0d7a2cec4a289e7121225e44fa89d7142a2e0c56a8a1b16d2384c46b88d511b623743ef8bab0fd21d6c3ac8ef109be449c75e80d307262c8c4e280e117ca282c11089b11e5640f43a283190ed52f962d190490e8a2fcc3d383191e42247a5c1c5550afe160408b8267238e25e44a28a19282623244668d5117561d6c61c8ec31d7a36cc2c98595012a11ec0d58e3a9677082c35e859d0d6e149c2aa859f167627444e789d513b22e0c4ef867f0e2e18c4a5890c313b92e0e293855518322fec4dd4b3b8416167c2938e0517062cec56a8b690aaa27944f98a0d1426384c46b8bab1de2034c59194cb1d192e0e293859f0aaa1cdc5f28e77170636e496893c69b73173435f86bd0d6e3f8448a898512a2289c4e58db9286d38168e385270b0215fc2cf859d0aaa3a8c4fb89f313f625fc8f2831d119e26fc72e87591356373c1748e050a222652751c59d1d463f0c86791e585be1b1c7a884a9267e01c41b39398a19f1af47f089cb18c652aa7f0c5a70b4a167c35e86b7063a1bf446488cd1aa22eac3ad8c47164a30e47db8ec30b2602548388e5a9f874b344f64ea38b3e27945088975120a3a8c13391fc9d47169c35e86b7063a1bf446488cd1aa22eac3ad8c391d86137c6d9809514dd39dea5a89fa9b733c1c92088d6970728447d88a128417149c2aa820b13ce27d44eb848717062b5450d8b690de2384c46b88d517563bc40698b2328c627125c1c9e713ae149c2aa89f51f22471c50c420b8a4e082c4e889cf1706276460c8ad513be2da433f8feb1646075c0698ef1108e2eac54988d716fa17bc85e89d50c1e52c260cc5270afe1604a648c20970727444e7896511ea4b4c2938555137627645c189df0cfe0d1c38f88d7175632847788c5709be26441ea83d31b722a5c4d386190bdd2e0e4ec89bb25a6274429385550afe160461082671706269c60c8bfb13a930668e389cf13a2259447a92d31262277486587e51aa22eac59e8fe11d86137c0e2809528c12e0e4e892d317062fee63b94a913212e0e4e789d518022d1439a851113ba3a8c4c8420b8a4e1554a618bfb15aa2da41058c1913fa27dc7f58b231c2619fc0eb81971b7a235c65085ef0c1e18649e389ab0e6e4bc45c14c198a4e2fec56a8b69183234260fd8fea98332fec2938ad516d22c8c0cb8dbd25e2034c243855509c22eac46b8e131f22289c5c1c19715aa36f42368c011b724c5c046853895f3034c86788d68417530c5fd85270aaa082c4fe89f7137e1bc49d888d70fbe4e1c4d582211b723062105d4c304162be459dc63129612be6a66852729862fec1058b8315aa155474691e51cee2be41758d090cb22cec2da88e10182255a684c6111a123f0a59dd33929312be62438af91676268aa66d4c317f65334110c2e90a4e2b5431881d10402088488382b0a99b149ca618bfb0aaa4794a65c4871b722be44d18b3b1425479651086f1276251e446a420b97f6149c2aa873704160bac6dc85111ee61b9c31891e527092fee8e38bfaa98326644e18c6398c6315a5fdc5270b0215fc2aa8bfb2982532467c54c18a4e15542bf858117f6532c93689f712fe0c741b388cf24be4bbc3ac89ab052e302c4ca8c612981532e29385551f2153261b392ef24be531e5bc91d0a747) (ReplayFast.packedGroup 6 0x284c9288c3094e329c461c425b8d9207f412d8bbd1bee360c8e38d7f248137de12d86c903fa2ef42968df69cdb07449654bbd84b627f44fa86c903fa39b45de8b68a057070c2e34cdb9aa21eb425882a30542427a5dec25b13fa1b240fe8e6d13f61ba42d68bbd259a26fc4d5834713ea07844fb92df0cfe186446b87df1942336c1614e6d8a5a41442da88a1095637a2725d02b1815362e151874495ab362c65f4a9f828e1b146b594290a750a6e38b86e9053529ee1af80f71645219e2438a7a81d7030407580b2909f06ac4d1429ba19e272a12dc8670d9207f454f8d831706471c7368e4b1afe37c412d8753001a2f2c817943f022e1674499803104a2005401384870c220a6c42790cb052e07843f28d510fbe170c61c81c3038a02d4a4882b50d760bac83d82c684b72a7c36481fd0d8e12ac2428867238e35fc7258e6d1706360c6f8825b278a450c0098031006a227c1288015004e40bc2cf86110536213c865829703c21f946a887df19422dfc2e18c390386071405a9491056a1aec17582c709ba4c9214dc2e90c6e0a6a54fc8670d9207f454f86c50b6a37a439b8c7d15de051c600932b1782097c8af918f1ad60c3c56a8de306e5463e0a39153055610740598e170a75457e24386c5056a455405a841d187214ec41a855515ba2ea49de8cfe84bf4f540ea825f22f137a61968de9268648dc01a807500e600cc8c74de994722e443398de8953f219c54f4aef95de279a682d385144d2a7e36481fd04b6414454f915f05620adc175948b06260c3c11a823706e6341403d8073263e1a840628a7900bd457e8a98329083a341463e84ab028e172c29d90bb26452a7e36481fd153e07549ea826104be4cf41864a9f8d9207f417481cf1a0a31f425581470b9650348af90bb0b1e4c8ca148de28b9719ec2e58a9ea2bf051c2559243276614ec182841d2815341621284a91a0a19ec2e5844715d63d2470d858e9a0b12a42128d0527760a0c99c8d96a0a3096c19690511d960ac4175948b0d8e2e0c59884ab25de01cc1b9505184b641440ea8261267a48da828c32d05d2073c1598a3920a22e44a4586731bd22cc425492ef263e0dca12dcf51170600d412d4867a2be1b240fe852d24224bd43188b79095612142d692cd1706004c8a18897109e227c30c829703c252a4433932501ba15548e2820903861774700901922a64c3409f93bea38b1f0c3e0820b14ae471297ac5ad25e94c9e2438c76a64b12a4255914318ee219a97ac2df259a4bd28afc6c903fa14b45de915ea62f2d3c16452d185d64aa2966c63305d247ca954d15322aa0acc0e980cb00bd457e2d68b7917061214255914322be227c44b886b11c618c486150978cde425a5dec2df16f213d439b92d1177914b62d6866d0a5a49e62f0810d0bb937de2d68d8324f20d94936857f1bee108c34c872b0ce246e293ccd83217249066f8926c8a5714ac18852118b5a360c8f28365022e15fc34c944d08461cac32b923d242147966c190b91be2045a3a9cbcb1b7a1d4c89d51d99cce164c22a914fa29e1a3a8dcc65725e248428c4c88323070d0c1488380a19f289c96491b8a03f31844e6500d87a64f2277ec58106ca1cba660c6b119820e0a10ecefd043a48827e3c65f11053f0e9bd87429cef507c73b4eff86724302751c2910d613a36017802b005a35d273bd2a90e1539b66bf8d831be233e2725cd7f1c7737c48fe8d839b06051c8514e0586c60d948fe4df180f21604a398db9884a460a6c1c69b046e01d42da84250cad35fe2bf90b908461a6497892f30a7638cc2e58d598616194a621c3632881306671985ca982b01dc5c1c5b523112da6a1889f296b74d7c4e54aefa94227ba2b9c63315c90c0637686f1144d08b6378829f1c95082e5738b0f0ae6311a0fec20b13b6285c4fc89eb03fa01bc95e822d0b3e3f8450794b1144508b64fc8a25257a285c4f584870de20d0470988d511ae2eac26f8ef111b61d6c75e88dd0eb2354428a8f91144608b439c8fc6845b0f4c3f489eb090e25344c08911141e391442482a7054a1cf43a28bf30f4e0c647908301047a08b41bf81a314dd2a4614f92b09297074417b41fd841607f42ce8f51264d1b0e3368bff296209a62e985e083fb082c5b48a2304d23f1c0fe886f0e4616b433688af293107f61058b69144609a40fe94b0879f28e429a42f78452089413d820084d3082c4f58b69144627e45078a2b0d86009417b85550abe158c0fe83cf143a121c4ed8a17129a260448889c904d226d4a328e5d0fba1f8418d831915ce2a4c7228ca90e864762134c9db13920cec50e8487142e25344c0891104d20b9c4cf81ab1846037439f87dd0fc21f8c3ef80b701762b9c549880d10023914271838107a60a54a2942699392276c5c180b50e7e267c0658a53007e09a451c870726c11cfe0d58c23182a23aa17bc20b16d2288c361802505ee252c1e7c20b14561cfc57782dd079d1cfe16d8a9085ef082c4f58a0f13f2276c5b48a23143a1b0c0128a2b090e2724631899f05ee26d439f886f115e2d6c06080cb14a633bc4454b5b85ce3fa419a9009203e10749778dbf020e14e2457c52314721c0c909473f93b627ac2438c63133e0b9c50b81fd0e7d0bde4e4833b142e25344c0829728ca39746bf81e10fc20bdc34182768e7f276c2438c63133e)) (q (ReplayFast.packedGroup 6 0x42e2671c63d06d601c46714399873228d6287849d22ca033417591250a1e0bac51a810d0dc50e6624e83c10e6a15542bd8723073216b44738f5487330e644ee89cb134227ec0d58c231e021f8a1cccb4f1ffe47544e889d71376264406e850b168a269c0f089470df223245878bab0732388a8eac31d23aa266c4c78e5d235226328eac1ab1e2e335a7ffcb4f1c4a196c4cc89f310ae270a77ec49d0a163d541e591190a7a462c2418402969f26744e389f713b2215ea0a8dce907326744e389d922c22d3c6e743c1a91a1274a63849d0782360c73b8efd0d8e253c5bc859d178220e439690b923ca19f43a98cf9001a4fec71d902f10ee004a41ccd831dfa215c41c872a90af19f4a024839867215ec2bf8753225249b408b800d27f606ac06e8013052e078498b8380878320e47ff8857078245245d380409fff3abc2bd91d50e55215e397872d2172160434d8cf9022e00349fd800f184244ec7ff80128783127441c863d0a161b7403f85810e520dac1408857099613341e092f890af480c29e852311ce120c329918b080a014c1308856a08b143c8224f3195022d3c798548d8a1652eaa39c00f1637003458d54718c622afa0f9c69703e523fe34a88fea8d707d41718cad19b9496e92d88e0a8c712a42128e46a7ef1a5c32b434d8a7614cc0b1834c92af096c1cf89570b020d946d7495784b618ac4ab4b1b979600dc87d4957873e255c2bf8b1b1b0600329d9c2eb11a5365e17493f696370e7c4ab857f04b6360c0078a4b8b624eca4abcb1b1496255a0b3c1670359292e12d86250b622c6c12d839f2882292c349808a94970e7c12d869d25e201dc5258d631b2d2c6e12d839f288212ac0a38b1aa8830d8c8805373a6e627a24abc39f04b616c49d989571542440400749578d3a0f9c301439f84b616c44ab41198b561b141f18505073e13e43718119008133ee3748cfb0e2d50c61a389caa6d726fc9b584dea85311c423a8602a84f27dc96a84de995f18ac55049578d8e128c25584a912ae32baa10ca21137232fc5094caf84b616c465792f10d8d32be12d85b1195e18ac12d4caf995e096ca108aa0a84b12a425593b2a843149c9ac4aa1a64a01c45508604a76700d401b860894970f9c5255283801e4caa657c25b250632bc2d98077028e4ecc5449001147132be9418caf04b650846fa852b183150869418a8915d601da941c25b0b625084657825b284a306431593b31b7200840079282a84b50849d9825b1b722bac3159283806e4a0c48b542184b616c4982d3050a57150c9108a390a8a294c11a852a975b27cc50989c30ac22eb29fbc6e307ee089a982d2b50ce610749828710a27b0b8c66e4bad975a44f2992c60918b2180a074c69501d132be12d86250b564fdc65783c9264932be9fb83c90cde2f34657541f8e6e3002a05c46f08d6180aa02c69906ca0d8c3a9800f23fa003408b8cf927f6004c2cf865b10ed30f69e48dbd18794f261718d92a77f11ac20153bba9160c4a706ce0d13414e7e30c8c48a73316bc03b4dcd83c219fc6534bb78dd21c6c5db8dcc8d4b1ba4352537b93aa275c4ef89d91a2227729b8c5ad046a406432a4c3d85c630f403882d2a6d750944df53578dd24ee25b4cb6913e938364cd899d1a2226626f7c5df04c2176a5adc9cd16b627126dcd4710a4f01e403d8db884b7096c25185cb0af6149c2828def09ee0f7c7068735267a360c6de4ad59396271c4d28ad50e014cfea4582b6a67b01ec6f853399442196c5094287850e195a996c905128225d4531532b806e00cc27e53258892176a98eca27219e48466528e0ea38b504c50c518f98de50d2867c9dd136e4e1c4e544f189461b1c01b8147153e15f4278800d01660aac6d3d427062503fe70c80ff1b4d33b6417847e8b97172c8679211231e33b44ef8e6b143628844e689b9263a268a676d211219e4c948c7804104b6172c293857d0af2155425191c511ae23743ef875922c24cac33f92510de20d0497a8d1119da34141e8850509f210fc8e688e10dae2f7a992c25b0b9614143189324887f102c204843f09054c9699286dca6574dac4d88fad13354c96a588736a31f484486785cb04b6128c284918f13be286c51089cd13724e7417594a9270e186414b81e1062e1b8c50987dd0fc2167c5ab8b1f152632f42f98209276a0f440e19357056d463e12d85092422433c2e585270aaa471446b87df29520bac371918f22c345844ec518fa38a23743ac88d719421f7c3f284a3231e4c926b6cd6d13ca4eb43b35325a6d626c44e289d7052e3a1c1c080d3033a13e41fc8122a31f128c33f925125ea22942cf918ea5eb270c9c389aea4a3269c4ea887d13752ed61758bb4a42346c412d51c7868e0b128e2d371130e4d6c38f51938b3e2a942e28659075a464a8c7c3d109f203bc0198cbd118145de39b850516bd457e55680711645433e12d84a30a0a3664a4691d09b330b8c6cc4d9d85c636721cfc409073e33aa6c9c35d1b2531f6388844b2441172e12d84a316f21b1c5c18de918fa50140a38a9f163a15f4867800d214a08dc8bc9153065210742e58652a19f0d741af92aea13f1bdc3748cfb277941ee3839221083a45da828c033006a0b526fbc347194d14ae295933a994f329c38c4d7fa7aa0c32520caef1416285450d8a190cb630e45208d18977b) (ReplayFast.packedGroup 6 0xa7431c82dd0a2601046754e1780e21554133857b13c2360c4e78dff1c23357c457869b29323d445c190f09bff24d44b488f9137a4c6414f86d31156295c5d48e2d058a079c07080e314de3ebc26f868109224632617c8af17bd2fbe5fe831911052f5e2d8945e97ab1964a4c4bd19fc23e4248bcebd1b662f5a422c9cf28de27b23c2c8ad11562c3c5d48f6512fd182e57f84de8b170a7c4224523890e1f7c5d587ad05863d942ce8bd089b70b7c92a4493890e1b2c4558ba909c203840718c571f6e3d945228d3d0f0a2adc05e83d91ede162a1a6c4930d825284958430987a6038c070945314de197c0e38c36834318bc305414980f201f46d785b11541050e781880481f7450436640f989fe2f52075c1f5240d01c607d849d02920f2c1e381a100e228ac18480c90a46388c03f8bef09b60d3403d8143122e14d407580b3098a03e44998c2f00810d360068dff0d320d3490144db82920f1c18481a10a46136a5f7d23b0cf5148e24e853f24564132184c149034242341de83c71c760c2403883cb075a03ec0398a2b23ee2a6470841a182920f1c07d849d0af615fc2c081a10192003434d904d299a148c5f78e17016614bc09e805f1c5648ee13182611995148e90185231f7238aa826c0c90a7e4b748048bef035e52f452941a18b0215fc0a483c7077a0f2c1d680fb034228ac71d923b209a21ba91dc149211b0ef403a4e3b8a7e43c496e4e239b0638ea038c49d280a36bc2d8869314a24ba403843f18c4226ca038c07115420fc430648bd917a28325aaca111e3626da184c49d0612321248bd3630a6106862d88693122d052607d849d03420524901853d0a7e501499b8b550022032426784ff1c4601fc6f78a2b1f7230bc84686990699423624183ed297530be06481cf19964bfc18b908d0d96276c511899f139230bc9b3508d915a22ac5878a5726ce50d498b89dc9f73014c8fc4e23893a360c1848fb896ab06845aa84ff276a4e9a5aac1a10292501429f920301f612745aa807f190a37bc6f88e23211a462c363508d918201ca845ca11170228626f8c07928c601d25aac53f0a7a03ec6c183091be22d549cc8117001e47f48fb8cf9098e167c00992a71d73070c7bb4cdf99be2dfa71dc3091be20032711d1f719f2308400792fb23f9321603d84231c8d2d561848df129a1136e07d83918d361e4a0a4c1a1093a29445758535285a4edc9858f87211602d40a4839100e6513a1c8c0fb028a2d548fb414980f2360c0a441a18afe160464281a109b6148c7118e3b07822f2c006803721f60e4271dc5231c46480c34d921311ce014c13085b10b6a332c1c84e23a40615042d6948120323ae434d93ce89b70684642849d24764edc985908b2642109420e805f29120e462c0857f01f628ac03a886f19f21b2c4568b0f28fd068664285810afe15ec2aa80fb1b061d4c43783c1179633e4006926d006e004c128801521f6045c51988ab175206842a092030a7a148c87993710a1a38ec8948a430d72315a0d0cd83022e28cc45a8b5311562ea452b8753093a132c845850d016a44a462b8e2311d6124c1c884db07aa06845244c85893a14fc8468c85264210749db8a5325b91cfe39f899e990b321473b53998796480c29e81d30652533c11893991eee003c26390f284630d8c11854d1801e43ca9ccc49d27321b1aa67c365028a40025aad26d22521d4c0d586cf16aa23aaa66c36725f1532e96e900923f153262188592a9870f741d554bb8c7201042034b939726263a9a6cdf123ed0d3624e807d08460d3403b8653019243fc9a654b5828614ea6f7c5ad1bdd52ce29f91f18cea47c2a57c5a5296552ae36788ad161e5112a0ad41513ad529e16e82d2990b1c8c393853f093a1b1c95a88590ce6194c6428538a9430d14524543b85ce47caa0acf2f14315016349872b01f614fc39d53bf943e1874508533d943e31244db531793f6308c4e552f98e761cb2931c0c9224903ee07d923b893a29ca1ccc9cb13f626dc4ee8399134147560d4837ca24b3ddc194825306253bf60d58998969f0cec1ccd4151f59081e5a78a1e81f712741cc82070af603ea103c399093a48d410391d09267401421f48bda622302c4cc42078a1622f431883cb2476081c77e4473811a0b621e0c57f0b02003a1ccc3c10e6a0e642398d83267a0c2467c447387320f0439a84730af62a8c99e8d83061236f2239c399093a11cc28586310796446477e857f2732051c29d8463277d0c2624e830888e70f0439a8399093a4cf46c18a3523521b1c4a7859d08e638ec3a98117001a40bc936912927f624cc0138251002a037430c81e110ee47541648683058e0d1436082a1054644928f2c7e5167944965378d74861315fc34c8423061214ec2da9262953f0034007803090730034007801288e715fc54f8076873328d41cc807f07821cd424e84730a022a8c91c80d301460f447ff883913ba286450f89cb1342284414f833b0356184416287e10fbe2a4c4008b7f1f5a0e040eb89b7051a365a41ccaa301a646a423180411d8e0eb4363859d0c8e1ccc19c8839224a1aec37688f51262275c4dd89d5134e0b148eac7df2195449689289b11416451630f8cd8a24b45143088cd89fff16b488c4473a35211ca780d43b184111ce285839900fe1274020847308c614cc29e84830c7a))) (q (q (ReplayFast.packedGroup 6 0x1d3c69e88270fa638ec4e18e450e660ce46574e3b8abe0cec8c68003185d1f4e5738b25090e13544ea89bb0fa6167c722935d12360a845628a6f08270ecc2094e178a2a1c4c133807109aa15fc67181fd053a1a6c20f84870d9622ac5d48fb7115a2b9c59288b50eb6295c4598d5316ae01fc37b84df1d7a385c1e883d307aa46344e1859f1c8a36cc522911d0e86197c2e088a70d6a0eb44d284791fbd388e24386cb11562ea47db88b70eb2295c4598d53115a2b9c4bc89d714162714722833b053e308c53a82c51336075c07180e1185e137c657847b08be3fdc35989b1051a00fc1738226995f2c946578a449c231b4c45988ab1526295c806918c99c701c44f5857f145a360c4e7829d00fe279c26a80790d9622ac34d8a57083e51f498c946d007e1ccc1738ce29bff118c94845818d36107a1a6c3d307aa0d3454b84e08aff1a7c14e9101050a01e4a20858105021cac2bf807499d7121c45688b715ce1d647228cafa0de2d82617c55f0ac6121c36788ad115622dc5738a5717521d645928fb720de4ffc522897f1846300a17dc31906f608f417d4c038eda1e2405e8c9a96c34ffc88e874306320dea4bfc6cf116e1d644598d53115a2b9c4ec89d50c3a391477987431806197c61b486f86321d0a2c0c0110b660f04306457f895616c4328857ba3be1c0c9e043c189520e84723429d80e215fc2c0829d07822f2c00680370af643ec12d457b8b0215fc14e83c10af649b4038943f0aaa21bc4bf811716c233e4184875317a23082184c071287e045c006803704a20054013848700621b3c64d88ad116622ac45a8ae715262ea43ad8c471d863d947898ebd0b2636cc1d68f6f29920f5423c84070c1e004c1848e5b077207947504b61853a21bc4bf857f0b022d8408b46c38b5a1b0a5b0c57f0b022d846de8bcb17be1c9c16c4bf195e24fea5b0c57f0b020f04006913b00260f042c0857f001a01c4a1f8a3304a200542bd926d0aaa22ac5d48ec31eca0f541e988b50eb6295c0138ebd231a308418491fd0b5a19b410e94230e2248843919496861303841ea83d301c6292451988b3152622b45738617090e167c722830916371a0c5b1497f853a15fc2c083c1163514be5e590fa853b0a74297807109b6096a297cc2f053a01c412d8bd716c2319c39a85b11b06099c2c0857f0af61554657852f19d625fc4df89f713560c745f84ceb995e01c42aa857b0afe16041338d83053a096c2d88b6118ce1cd4617852f00e2096c5eb8b21119223346a88bab0eb6311c2c983ad08f23d9c8f0476980561da2297c93112ca27644e88ceb07a23d944218bab15ce2c3c430907d0a5d33ae3159324995f0a74038825b17ae2d8463387351b0615ec50f89dd13960cec9d98398985f0a74038825b09b601c414e825b16c2319c4f48bd71352360c4e7873513da0c742d8869b137a4c6414f903d1dba1ffa5ebc5b10c5a07ca5b0c07104b616c42c0857f195d2a464ec8a3313ad1e168958a72853b01c42bd8bd7053a15546c1878503f922263a28888922f2bd44bf478584ce1cec6af941509261e1430b897d129224344fb89d9138e4d1450f8fe1053e1bb46c247858d9622b445588b50f0a2b9c5878a570eb600bc4bf83d507a62c94733852f231a22be59089ca8a5f2c944ec89dd1d7a311c6d985932992220c48b86630e01124e4f089e9145a37fc4e7429d80e215ec5eb8ceb0926167436285ad145616d403a852f06ce15fc14e452f8a2a1c4c03885550af6099c6c181fd0dee1b2c4558ba9116a1d6c7338e17116e1d6452b88b31aa622b43f48ae716ae024c5b0802f0a5e27d447e89f7137e27cc75e833b053e4e1c53a81e70bd6327c9a58e23070e197c52e452f805e145438980710aaa15ec1338d8303fa1bdc7338e1701261a6c2438b251d86034c5ef88af0a5e0f541e9918d138e2a440d1833f26ea036c1c08317131e0a5c7f489a48a5f15544e294ad06760a7c06080b3024e14bc09e8a530e22194c18b822b05f52d8628a871300e215542bd82671b0607f437b86cb11562ea445a875b1cce385c45b875914ae22cc54988ad16ae509c7b2936b13ea23f44f9833b053e4e1c53a85ed1d7a079c7118c2f16c1124e6c18bd70926183ca588a2a952332243b442698cda09a4773449397ae33ac7088e3b0a2a1c4c03885550af6099c6c181fd0dee1b2c4558ba9116a1d6c7338e1714ae124c48689f7142a271c9a283d507a62a42249c5150e2601c42aa857b04ce360c0fe86f70d9622ac5d488b50eb6399c70b88b70eb2295c4568b570d36124c4fa88fd137e3af419d93871c5a079c5ef86c3115e27cca4c86591c45124e01785150e2601c42aa857b04ce360c0fe86f70d9622ac5d488b50eb6399c70b8a57115a2b9c592849307aa0f4c8c693c289271b2c45a875b0aaa3af434d8267138a2f7c45794990cb2124c23d845f1ff938ee28a871300e215542bd82671b0607f437b86cb11562ea445a875b1cce385c45b875914ae22cc54988ad16ae509c7b2936b13ea23f419d93871c5a3af40f38bdf0d8627cc2cf85ed1c4622bc5b04e23954a362485594c924e9385e96988f51262275c4e889bb09be13841ea80e101c629bc52285a70542202c72f4ceb9b0615ec0388bd703fa099c2bf855513c227a44f38a2d139e37fc1b38e170b5a0a762da918b24be) (ReplayFast.packedGroup 6 0x14dc548421d81460a74038821d0612099c920869908464bc4979853b1c6604fc0a3805f114214ae2da8a7886130aec1b090b91b721d4a133c29d04ce108c978853b028e3052133c52b06ca0ce4038821d053a028c7c58c4319f244ec006800f022e005401382510d9e0c2445688b3115622dc2af8ae71aa62a4c52b8759188e41bc3c982670cfa185c8118edc8a57087414e9264843b028c14e852b1ab2087493683651719356634c8d590e552e3685c873324da149c29bd30500e619245c6452b85760d8485c9237256a1d4c51c841d028a14da10ec29d1ad614ac10e85ad0e4a4c12295cd6b0d3219f4295829d0dee028c7c582f10e26145451586cb050222b445988ab15262ea47e683651fc2045a7e6c29d0dee028c7c582f10e2614543978fd91fc2149c03984ab1f993f868068ae7164a121c89d800d001e47f41c88ce304a2167c5b181e914922914405891a9fb3045c293923d00e63f369ee907b268535ae14e8d6b0e6616b433691db0ca2502479f4d6b853a2a4429580a31f1628ac36588ad15ce22dc3ac88ab05021ccc3958d6b1f9a356621192f11ab13f3614e91db06722c945d484870dee0bc40518e0504ce44ec006800f1c8a0e44671825120de44741bd8dc10fea1c4411d8a389ad72a447c58117084648f46acd2f327ba1c0c11a86528a57028c14e80711ab21a64621943f0a4e39dc0398a8920f635ac2954d59853a028c0388a910e661caca1f842325e24bcc29d87031ab13e2e6d786930b620d94395808b084651348dc43f18ed62fcc3a283f101c23f627a5c0c121f92c465888c289e0741bc5878ae7090e391480d83b30e9a1dac3c48ac5058a2a0407080bc9dbb40347c594429cdf41cc7374d8383a2379c9bc4c1783a20b9c158494b85ce252a1c8c3d507212f9e7df8b250d621abc838911c95230d943994a6b83d22d8a49dd07316c115fe0e182088af703c4a53441f805e00ac85f893887e31dcc39e80e121d50e462af8f64850300bc0159091127109f698489c284cf0d9441c426584ca28741f88a0c84cb24ec7e689b481470a7403880a304b618ac0a440a387220a742c0857f04ce27e434d8da1014616b433690e0814715fc13389f90d363684140827d053a1cac6c184a300e201e420f80a314d613cc8ee8463083a2f9c283857b2976190413240a3853a099c2bf89f91b06276c4e4829f0676107c515807f141e128c03883d1152213dc06980a308c62f9c20680391be226d401f899f0356305a6f8ca17139251940f087e115262dfa548cd83053a099c2bf89f9143a276c4e4833b083e01fc34d8da110820a0413e82850e56128c283899f111615ec3208653083a3d9c4da933528c9107e34d8da1050a3d2a1e7c0111db90f0681482c284cf0a7434d87931b060a7434d841f04ce01fc1e78a2b0782128c6d08339050a09f45488df1142a271c50686cb053e3cd445688ab1e0626ca6f8ca91053a360c34d841f04ce01fc1e78a2b0782368419c828504fa3d7c140872b094601c46f8857b0b3a19049878463083a2f9c3aac29d00fe1b2c4558a571fb61b2c45b8759116a2d4c4558a5711662a4c4568ae709464ffc3aa8fe10a0e263c5a889a504cb402496e826514713f8627b840d01a603bc01c8eab131d1d56251829f270e38b416280d30eaa2b3c27b83d10bda3d9c283868105de263447080d9016a48242594fdb8946271414f82c501a62b3c27b8f670a0e26c45a8899a95230a746c1869b083e099c03f83cf14560f046d0828504fa210439584a300e2275c4ea8a910b3e22cc45a8a9316a637c42bd8641261e118c20e8be71fb62b3c056892101de14d4a5d870714723f7e0e782b69fb726ec4eb84a300fe0f442f981e1134e3d9c27b840d01a603bc01c8eab13213d9e1fb8223039e28e496e4f5f894601c403f89e7139e26f44f2829f0d9a3cd445688ab13523c0e5ab8a57058a034c56784f707e60fdc11181c3039e28e48c943c1a5de0a746c1857f0d3601c4133807f079e274420f89bf13ea0cec14f8df107823cd44d5914d0af61cac320930f17df2f9c2318dff1fb6100a320c6411ebd15ee34d87330e560a042bd90e0878301e403e83c107d9099e14e869b083e360c2bf91010b62052414282810c1a477c32881510cb20f8c307826711fa24e44fb89d1137e1b2c31788b3116e26ac6a98759207a0a5c5f78d94878300441e04edd87b64772750c03f12951e7e79082fa843f070c0e8821e8827104c3098f2f13a9104e36588ad161e4b8c36588ad15ce311c1d983b51872121c4558ba91f6e158c2af8b25116a1d6c52b88b315262c3c590901b12ca26ec415874f1a7a02e44138ac508261e7a733c9ed1e5e273a2bfc57f07230a741c84e5b8d9622b45738b2520da2fcc1268249186d385e84982c10be5338e2b190828827158c2cf848709ba03842f98413149115fe2bf829d1b0601fc67183cf80f201f434d85ad0cda37949b2927326da4bbc1e74ce399c615fc26a80711b0607f42438267053a28ac36588ad11562b9c52b8ba9164a3edc34d841f1c2e25f450a89d9138e0a7c53a8e3b069a137a70bc07109aa15fc6c181fd14561b2c45a875b27d61454133807109aa15fc6718d83053a01fc0fe8a2b0d36107c38986f71c46121c36588ab17523edc4568ae7164a22dc3ac8a57116a385c2b1855f00d6)) (q (ReplayFast.packedGroup 6 0x4d614e8135043e0c2634c879285f702d46df421f853a028c10f8135043a49941b494aa843f0bec0388135043a0a7448b8e67061201fca0a821f0a2a0fd210fd4150b5a1b3c45688b315ce2c7c62383ad0bbe276430b821e85f70a7405182fb011604d410e926510820da467c800d022e47f4588941085f701c409a821d0146145418482fa89271a0c53542fb922e0beca0a4413853e173a17dce6705f60fd624386cf115a22ac45b8ae7161e1fa452b8ba90eb22c94457841f0722338c14f833b14ea4ffc83782c503d2079c52280e10f4a1e7c77442fb91ea24c44b289dd137630844ea86cf02e6184c2cf88ad115622d48cf8b0f17521d6c1da901b07220bec1a18a450ee61d0c72d8ebd2132104a184c135053a20da17dc48711ea24c44b289dd1376275436788ad115622dc64d8ae714ae1d647818c46826b0a74051821d026a1a64211872b00f60bec362864114a214ec329870725ae43fc15b42fb88461a6403d944d0cae3d4451c90ff220a4b3a09ac21d0d8604d414e89f701460bec04589f5146622cc549861724da0da4399867d13e62d8c0eb92531706228217dc21d0d86087409a89bf014649b4038829d13ee27cc30e86cb116622ac45b8d5314ae1d64184807f05f60ce481288411f320fb45f784930bd50bee09a89f3053a0874051926d137e01c44fb861d0d9622cc6a988ab14ae22dc3ac830913ea167c03f8a93115a1fa44e8829f13c20cec7cc82fb07da2fbc1fa86c51c3d0fd636384ab11410bee2548aeb084a28e4399853b0cea49bc33e8127045617b418183d10d720bea184c9f70c3a274414f893911fa36bc34985b1067229d40eb86050c5e26ac81e829703ba1b1c18c8e6f292a2f5435a4135843a1b0c10e813506120fd4249c72517bd0fd614e80a3026a022c10e830900fe2e0c1f6849307ea4d62249c0a3053a01c46de800d25162a7c6ff8e4687eb1b149974309853a028c045807f00e21ccc420836907da003418485e7153e37fa184ce470d8a195c45d9166811736bc34985b106d2022a09ac29d043a01c405183f50cfa1a4c03f81350b5a19b477385db21fe0eb480283bf0d9e195418488ad116605cc5738a93188e26f44f38a2d1b56149a09ac29d07ea1a4c51580a300e2087424982810d9622ac5d488b3152601fc33e87130a2a04d44b089c5138e26ec89d89c3072205cc2cf85ed07a214ac19e826b116e1d6432f8487115a2b9c722859f11662a4c80688ab17520e445928ceb20de514c77d8c388a570a7424382fb0d9622b457389c31c8a05cc4e38961164a0a0445b8759148a1dcc72d852b00e226945f78073228652d2295c29720420e0c32f81a90e850bee6ae88c0826b1bdc36588ad15ce2c9417d829f090e22ac5d48ce3116e1d6452b833b14ea4ffc295853703c604d229bce2314290bee24386cb11562ea46718a5711662a4c45a88ad12ca275c4ea8391201a2d8c17d8a49054634fa249c0710d9622cc54986930cfa23e44b48935139e26f44f389e51ab617b41ea8e1087eb0874051829d0a6e21041fa849300fe0fb42e985e78b5a52e22e9c21d053a01fc24380a306d640942f58173067201c451586cb050222b445988ab116e2b9c58f8ba90eb2174c4b089c5138e26ec4e183911c8a2fbc6ff89a5007232bc14b81df0419174e28a871300e2087414e8a2b01460dac8128e510d9622b457385e7164a22dc3ac88ab175222cc58f828100fe17ac0b983390dee41bc9ff85d30a564f122f3cf0b2635174e515848713ae27644ea83911c8a44745f78dff134e00e40f0820c8927087405185b1092619b4a5c85d328cd124e2d8829d0a6e0874420888b07ea0a7410e85370672028c1b588410926271c4e189bb02e625e414e821d108243ec2d885e692f31874365848711562ea4478892d07a23d94271862f0abe26946758b510f1e3e6c07244938b62124c445c5e70c09124e36788b70eb222ac5d48a571166354c2d8860f09260a7c53a82c503ae038430683d11eca18bc6178dc703ba37641c089b30fa7164435944938b6205cc24990fb0bcf1b1c25580348927121c36788ad15ce275472289d90c1e22dc3ac93ff11562ea420f906f164a22cc58f83d11eca138c317855f01ba03844d3911d185e25fc0ee875f184d0fd614e8537014608741b590250bd6103c0b98841067201c447c8969126a273c4de829f07ea01fc1f689e7145a1b4c45688ab14ae29d4162946d03d2079c070849314de157c26c8e11152e179c1cb83ad28d22fba2f5d2d9292a14ea1fac36b031639442d88071137a273c14f86cf1156295ca3e8a7503ae183430283f507f204740658a7314a65254a4c4537853a1cca295c6cb11562ea41c888ad15ce2c9452b88b505f638b470881e90bd638ec7b242fb86760d0c5228d3d00d620843e9413595ce2c944bc89d7138a4e4c5058ae720de1fa42438e450fda0a7c16280e10e8e0fc43d4813505f5149e20788f912d2279c4e78a2d137a0cec14f86d3115a22ac52b8e2d28da0b140f480e1092629bc2af84d91cc616941cb83ad1d022fba184cf0122763084a1f800d022e0a7c243802704a21b3c45688ab116e2b9c52b8ba90eb241bc6118a75058a0e4467181e901c2300a10ec0a3053a01c410e8267269a1a6421192f125e614ec719813f028e017c295888a84cf35648fb852706ca) (ReplayFast.packedGroup 6 0x33f6772807112fd33ae8ae89ca98870c4c1868191214925fe621897f13c1173673585cd26b532be49b89f0992326f46da82c8990b0d1c4e04c4392fe349a617cc6f1329309e2e68e2c9843314451393690e2d30568a983c71f41300e2ad89c097e314045a24befa6c2017a5efc70d0e1e19d45fb4bd58cba37e25e6c1d300bd2f1663189cc971b1024206846509062f3422086c51ea9081655286b1237e090c1029274806b129401a4a9f80a648ca433c62d0dbd1fc6a5f85b7153e1fc450f86eb05ca0aec084848f0aae24344a488e1016a033406089e920a230e41c288351012146428e8c3910762a0c41a8ba910ce3b0c786845702fa03943c788211de64f3420847f185ca155c2db94bf0a222efc39a8a210dde1fc446b8d5115b227a461c8b11816a238256cd015019a1c1c80483c709a51fc638d8e130672276491b87f0959f16c4316946a953f183c54ec511172d2a469a984b4850f14841434a79832e162253ac3dd077e101a535c05f163236022c7c9fb17a6281a2c4c58900e2163a530c4490a9901be038806e94a325fc2594a398d96288a4bfc489090e27c24bccb6913f924ee147833d1f39245e2d58d5491ff02640ae8a5c91e7343461b4793891e1e4a092c0cf05d6143c8ff8124915f078454e8ca891431224504488b81de4a0241bcd99246a141412d89fd1d76282240dc6c105460a842718ce314dd1e7e4e689a3035603744c4895514421e7c40d89df1846318c3f187df0abe158c5a988010226460c7d69266903728844d181ab065a0e7c29f94390e2220dc42082e90db226e47be8fad016a200440d810e90830acc8aa80cf04c2017a41bc39f065a14fc33987108f3f0ce47358b31065a0e7c09f853f242d1e4e26a8e2f18ed1d5603889d28e7f123c84d46c38e461c940cd46478b5a40642f081d322d610ec02f464182f205dc16245eb82d652122f3c1d30bb9173e6de8bcb17e1022e6d78367011514de3148ff8814745fc051452799220ad21f9c4791b29028e30b86cf11562ea452b88b3152622b45878fab01450dae1b0872e853b40341dc40a3961e435c243876b01462b1435f83d31c2d080607182c8826b21245e282c28147121c72f85a50b4e0fc403393f080e301c409a825b014616c431294250d8d028e038813512ae028c14e825b1b5e1a4c10083f306d621042d8862b0c0a511c7198c1921c90fce2d88daf01160da42118df528ea23fa1ccc9ed139e26f44f489a9063a4164655413d827a2752184c62d1875099e4ee9341073108769868232840301c409a825b053a33f209eccbf134d04d609a829d0402099c10e84a300e201ec85c869908462c745288c85027a38cc2a994752321087610e820101460a748fb948f014608748fb82011446099c4ed813509460a744e48b21119e174c3ac8dcf133d080613381350402108c1f9420184ce087409a80a3053a47dc10083690c8e3682100d1f704022b3c8e98195084a179c6d04201861201fca5891f70bd6276c4e4830914560f445078df1136a285c2cf8071067601fc8fb8173143a27ac4c08911094636843958195206613dc51c85430e061c1c283899f040206ac7b3828d04b20e0415b8801016a35443ef8ca1096638b42f6868124110c2629391f684cf0874051829d04ce0c249a64267843a028c14e82668a5727b44f48a4313c90876295821d053a0c22295c21d026a0a742118d5907e70f7c8e9421d826a0a7425180a3043e08749328071032214d429d841d0aa605b40c88195263631a210ec29d014604d4251821f043a14ac03f8641032a40cc56784f714720fbc6f78135053a128c051821f0c82065410e852b159e0da436788b3152628ac1e882010d8e16741f985cf0bda1cfa1f9c29d014604d4251821f0c820da429582010a6e08744208195159e174c0c8871302e60ce41e886c7263602d464d848b0b3a4cac04986cf116a2d4c788875b1156295c4598a9314561b0c39f85f327be09cc9f583f3138e47642308a4887e704d414e84a30146087c320819509ee0874420852b159e174c1b486cf116a1d6c819817316a63c4451c86752656080429b819106720f44363931b016a326c4558a570d861cfc2ce88b3152628ac2f993eb04e64f7c29d864d116e1d641f783f30a861a043aa9209148a0a344e1898f27e624ea39fc8b70eb222ac52b829d014604d4251821f0c820da410e852b0ba640cc51c86750a860ce403f8a1513363f6c0d5828d07011b0e360896513b226ec4eb868124120b0a29bc135053a128c051821f0c8206541b4821d0a562b3c2e980710d9e22d45a98f11116e1d644558a5711662a4c51583d1067205cc4b48935139e26f44f389e913ca14dc7af8993053e376434093f3051a24ec522464781fa17ac5674641853a04d42518da10146087410f864123a610942f34641853a04d46d080a30946087c2f5c3db0bcf128c3638647296a4caa2e9c0f31da1173e4ea8ad913ad14de4f38b8113c914ae14e80a3026a128c10f85279b5e06541f18ace87eb27644ea8a4313b9087e0069282843b128c9ee8675046a0cbc8bc8a61265504d6038821d026a07f434985b1043e108ca2686570a4223ca10fc21d053a01c409a81fd0d261cac051873b0b62022c4e48daf23ee06440c5869313b627e42f5841d0d8e4024a4a949914a605c405a80cb0e7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25cc09191f7001e00341288015004e0ce46cf8cf90dd61b3c4568ae7161e20cc3e3889f091242cc86b94110df212c418b83230ea610d41878bf306860d1409387731f9e1164a4947c7824647dc65e926d001e003401b8dbd24321f1c10f911f2251367e120927d1d260ce40388d9e9d27080c7494cbd8672090493e80710406003c0068cbd112e367c749c5cf1e01367e007800d166243c40a58163172132f66de8bcb197a2bc47804cbd848249f419c875306860d1409191f7048249f436788ab175222b44198b0f00e225cc375848f001e003401b8251002a009c5e590fb022e2ad43b98cbd062e0c8c192830f17e6049c28f842f0df132f609191f7048249f403889730d9e22b462ecb0f2165247e0e88ee68483003400782410cfa00dc5e58df3022e21ce33f88388483090448f88d7169621ca48fcdbd001e2f2c006871f06720d1c16c889c8483003c00685550ac2156c785422f8606247c120822e9617048c8fb800f001a00dc5e5860f0c3a185c8fe8117149716ac304487382461b3c8fb43f3a19a15ac74941239496048ca3981168247003c00680370062048c62e843e82473174007800d0c62214c2cf860f0246292c03883f3112e1cd44399133161613248fd8bf690e700dc01890f3080a19cc43943f3801e00344298973002600dc01886eb205e475c6cf8cd88247292c038897302461624006800f002600dc018867d1ac633e43758c5d087e183c318863710a640bc9fd859f1b6e336446583ad1aa60fcc2024c5d949601c4007800d024649b44b985571b7a2f2c288850b2252227c9938c5c94970034007801324fa292c08b867f0246162493e800d001e292c7ec811724da158401b80311e0e1c5c30788d7087e1f945d58511298a32f48948c572275292e3158a4a9e0f048c936927d0ac216242f28fd90e2e235c3f28cbd19423c1a65ec12324da003c006803700621af4243848f113e1fec285843f0c62214c9578cbd28353f66007800d0dd21bbc37888970ff6213412d849d0a7e52cc9214f07824649b48068561001a003c12880151b7a2f2c38b8f0711ae2eac2708fd90bde2a5c62e4fd9824649b4007800d006e00c46de8bcb0b3e47f4318843f0a2244a462b8c5c82471414007800d1b7a2f2c091902518bb2ab444e4123801e003401b8dbd09f6401470c84a312e63f6444f855500621b8439a8cf918ba16540ce81ab024644a262ec86110be354458790af18ba42ca812c00f001a00dc01890250dae10fa812c2e90576003c00693fb204a225c006800f00260a5c01b8dbd09f638642518555192a44a40d5859510d21d647d6838306723c0418b8b3121f21c3a812c00d001e004c14b8e19006e36f427d84a312e63f6444f855504a200543758c95225206ac2ca886110be21a46a88b0f10661d648578db71f56435c5908fcf17fa02dc5269288a00b003400780371b7a13ec70c84a30b193f8606e913123563bc27edc55718ed32762448c9d17c13f66280849b1c313f363ef88010701355e377856b0cfe355c38b4c7d8b5a01dc0398075079600cc7e68c7d00b6017433b8a6b1e52178430786350c62045c9fd91f71722213436988ab14ae4e1c388889d0552008a63ecfcd00ee0f2c01b8031090643cc203850b0c4e01bc213866d0bc231f488d4fcd87962fdc33c81d30bc13e6e45a875b0b261654456883323b2291423e87a51042054c7ccc4110a353e2e30e88389ecf016411a91de9ebf003c006871b16ea2c142aa8f0ba4da1fec251932a8fc30b94732872705a5097e12f8d2704b63c2c6ad425f9ab61f8412f8f0b8e6e3b323f0c2e919e1097e50c89cb136e07846ad8501093626840d5825f16f22864280849b14221f844a78f0b112e0324798c4cf088a221a12fca27068e1aec97082c30fbe2de44a78801112e0df418b825e8fc326dc30a89cb03c24c7486785550fc248e454993ec9e1714048a9825f112d356e6ad89fa9e0744dc4ee829f13953bee71c88189dcb02ec259445b8dde116c38b4ce185d6338474f818b02cd1a9619c86a49dbb16ac81c8e7e8a9f454c7bb854f0c860c4a768c445056e4c34264854c9d0327344fe89a318c6277a735ce0722923b1a680cd010d95399e05a80cd096627ba731d2190999396e029816f0b6a11141cd910300bd391e4b880711311000e5878ae70dd6122485986f9096209340ae84350e9a01443c48815017a000c04c91949c771bac001809729263f3c719c4590821388e2b08557139a01c44e04e1f8352055c1c14e17938a273433f8e118ab61bbc38b4df98936143c0928a351f42459422285509ad727344ef829f1ad5097e06484a104be133c26690f5088a37d602c85509be3126c5394def8e7e266212fc25f1995373e4618add1c1d21be18d886e9b8f3cf44c94dc39e7a26526dcca270ab6281a65accb51085368665682d09ab7356c4d04c9393fa26fc4fd8c2f0dd2324a6c0c9a30f271e4c5044d5b9ab6272a6b5c5cd139a289c4fe89a31e62277a616cc2d132d2fe647080a724b5238e2b08bf911c5356e51392c92262356a6aec5611ab72fe45d84d5995ba2f825fcc8d70fbe2eac6e18bf89aab235c46a88db11ba3544587875b0eb21e7486b86f90b2a166c9f58381086629342ad85650ace2fcc49e91bb1359349e4d089cb144e281c0d5855b1a522f82686d3b31329) (q (ReplayFast.packedGroup 6 0xf8c3158cc30063389c21f402795ba20248444015976a142467080f507f213ea009c55b1c250036120927d001e003401b80130a5e045a009c00f001a36f45e58015113a3034007800d024647dc00993fb0c3600c493e86d311562b7401386ef0ff6173c93684a3043e155414645cf80264fec09191f70c3600c493e86d311562b742b0828d90e61c7a128d4c90961009e09191f700264fec30d803124fa1b4c4558add1ebd005609191f700264fec30d803124fa1b4c4558a5715ba22cc54988ad15ce003c006803704a200540138dbd03c20d1c79582c920ae1aec35f86c105462ebc14687190be6155426e81850d1649b452284fb0e820e1c27f84b1113d13060f08056851b2e2c344845d0be9078e36086bd0c3632a438a8f34806336f40388973024647dc00993fb0c36003c00686d1115a00c4247926d0912227c01b8aae8063048c8fb8cd1001e003409191f703c6214c2cf807112e600c467c86eb10922d5c389801327f600540138b1f1526130478d8b3d051a167c30d81e119520a8c150905b16fe117c1c388890d1d1306007800d024647dc0f188530b3e01c44b9803119f21bac4248b5700264fec4b38b0f15ce186c1288015004e070c0e284c1113e0a3415d8c83198d0a363a9828c89831bac85793cd09620ecc2df88ff0dfd00c65ab800f001a078c429801327f6048c8fb8fd71156295c2f280310b9e130441c45cf824647dc00993fb001a003c89d9387109a0cb47658cc7016a326c44f44c180264fec09191f71b7a2f2c16c802306720b745a891288063003c00681e310a6004c9fd81230bca00dc01881c303aa3c6c02e83ad0c72120c20341e380e225cc00993fb024647dc30d800f001a078c44f84890d9622b44598ae7163e130444b85cf0ea6078425980b51d96070c10482971071173e09191f700264fec007800d0c361b2c2e7889d116e1d642f28dbd17960b64011833905ba44a47d688388b9f003c006884d024647dc00993fb0c361b2c9c888aa8983048c8fb801327f6186c007800d0d9622b45879411001e00340f1889f00e225cc09191f700264fec30d86cb115a2c3c8598ae7215e057437586f9049a005412884891a8a10d45f987a30ed6204c41985b705e20a3e7ea83890771078e0f1828f19f111663418f9a851f0a343a982bb0026048c22c8317051e070c663428f864a004c9fd81e1024647dc36788b3163e186c58088b50eb62a4c4568b0f00e225cc007800d04a200540138209052e0a3c1ba83791e6a1afc65485f31b6e117c2fc882a88b3004c9fd812323ee01c44b986eb0c362c52146c12324fd088e4558a5703c222cc549861b0bde1afc16382c3030616942fa8f95163e03740708a6f0e7a3ed47bf41e3801e003463e4013802647f409191f70d9e18d445b8759002647f40e8800f001a11640188bcb044a088c173828d1f3a44a20bec6291495004e120927d00e225cc0098cf9024647dc36788ad161e36dc22c812323ee004c67c86cf048249f403889730dd64f8c006800f116e1d644558a5711662a4c4568203006e094400a8027179619948ba865b0ed62fcc3a187d721f63e2c08b859f02fa0c74426875303c60a84a2c41e38b3e17f43d9883303962214569884905461cf41c383890be617b428c81e908c21a3a0bec37b05323ad413785ee8027048c8fb800d001e004c58586cb116e1d640be889f006236f40f18317098244a417380cd02ce046a260c4591865078e0f18dc10e21078e09191f7001a003c009824124fa2c2c36588ab175205f444f807112e62fdc0e78333097a0adc9bc9129098e130489d873f1c3249b20bec203001e00342e7800f001a05f4426829f048249f403889730de6048c8fb81e3091211641288015004e1b3c45688ab15ce2c3c419884914ae12c4a22851d0a321674a39838d1c5a103c2168117037a167c09591fd047619b48b5417d824647dc0f1824124fa01c44b984890406003c0068015004e0bc43e386bb05460a8464d86cf115a22d4573883316a612c428e851902aa0e2456287470e7a1e9c3c4875d026602f401e819f02fa044a3e3c00f024647dc0f1824124fa01c44b98489001a326c36780b5115a2c3c3e38853197a225c19692f7191244a265ec4890dd641523e3c24124fa01c44b981d11d960adc68e8cf883c7080c007800d03c6173e2e7889c83c7003c006824124fa01c44b98489024647dc22c8251002a326c36788ad11562b9c52b84b103c6213437983a5053e38b40c28095109251cc1c681170ab229220f1c12323ee1b3c45b8759048249f403889730912326c05a800f001a1f1c44b845903c60df41968d9e83c70bc409191f70d9e22dc3ac88ab14ae22b4573824124fa01c44b98489193602d4007800d08b200dc1288015004e2f2c0ae8e9303c61aec16182c5030a025487d811703d2079c2ac8ee883c7090493e807112e6122409191f71936057436788ad1156295c3e38459001e00341288015004e32f42ac81e29d270c5c22c82450702367e97b81ab2251078e2448ae7096220cc769842d0a3e3f5404b81810f4e1e943a28a45158a078c1614cbd9936057412880150fe91f1e120927d00e225cc244812323ee003c0068251002a1bac36788ad15ce2c3c41990af0962435c59086f90dfa093421a8bf30f462fa47ea83891c651166120927d00e2) (ReplayFast.packedGroup 6 0x2b424f84a10dfd03460d78170815b179405680c9129e1bfa056d015014e0acc7be84cd099e45245fb8549077a47ec36b86ff126601ec0a69486814f0cb42fe873501a208542f2868f059e029c25080c9015a0acc87a82df22921b5c36c805d099e498c0a08933043b01f41b940a78d1e0b3c19c85fd042a0e7c0688735006a0cb410e80b5291602ac06280a70626369c12b805f14a62e4421d84410d8e167432482c10c860dcc6f18eec8c870cb401a85fd0e6a03441cf82150d1e0b3c19c821d016a02ac053948b018a294c5c8831304ae017c21d84410bca1b1c2ce864905820b7c6cd91d08a5f1c7c297871a85831794717858712fe190c1608a7b155a47448af81d708ee0f4436a84df1086211c5d58ae710662a4c46b85f70be61a9c2e7908914411a3e10a85e501a217f439a8035065a39b4020868f0e92369c187866d0b5a2de473681fb015602bc1598aad0dae1b641b985db00f624ca3a4c0d101622de2347c0d1094e2de210ac0d1042a129c5bc821501a2129c363839f0bfa1cd401a80ad043a02d42d8899b1436279c50081ab0912156c5ee436f967e12ca12bc05d04ae15345c8421d873e0cb487a805d00b21534a6540ad859e0344253839f0bfa1cd419680c9199614045f8836f272e4f541b9831300fa02b48bd4215873e17f439a8035042a27d410e82cf0672190e4fe89f10dde38bc6178b3510b9153e16f82b2843b00d44ca85fd073e27dc39a8e2f01a20cb473685ab13561b1c0588c2f061e21a419c92da842b087410a80d10bfa0cb425080c919960acc0e986d917ee133210ac32d01a2087410a82b301562de210ac32d006a17f439a80d1073e38bc10e854f01260bc416f868f042a0ce462f80b11661153e50489a31436123c2d586c70156153a10ec5fd0e6a0e7c71780d1006a0cb41678339043a28244d1848f0356190c4f78c770b2a273443082df1aa25152321c0c90a9f0acc16f8c7713990e7e06880110bfa1cd41cf849d1bd10b3e068832d166202a452c90f4843b38bc04982f1059e085416f82b3043a3fba10ac97f042a265c4f18fe113810b3e00880c919960acc87a82df00ba09841299125188605041b9807d0483109c3294233852e187c104421d92fe0bc410a899713c628047f089c105be0b3c5b682b105664f549dd42158dde432446b88d511b62eac419875b09be3af475d8db30a3a14642288133071e1e9c55b83d881a317f439a8035065a03445c88659043a255c120823305620acc05a948b0626369c18786430c7e19149ea83390dfe153c1af8c3d0d8e12941d18fef0b0e11dc0eb821503ea11e436a8a1b14021d245dd46d59c5e1b543a989ef225a20da3a9c75314061d263a490c88ea719fc3b3871f13fe1d2646d875b1d751b564fb89fd0ece27ca2a7c3390386255c1b98de3032a153c36a86c7094a0e8c49f87488a9f070c3a9854f0e931a3c16089f713e226fc4fe89f30c221d245f042c18d1e38bc4bf82c1139a31dc4d142c18582278c4f489bd1b6a1bbc350c67f07e50b0616089c114e24322160cfe11332265c4ce87670b3e1bbc724867f05820fca347c99b0d1e286a2a7c4a509ed08ce2fe8241043a03445c88035065a0ba416f91490dae1b6425f82b70466522c02d80590626369c2a7863f03f21b1c30286ff094a0e74807468f93ea279c7f089c48a5f1bbc33f8a02897f09840ea424181a219b45c8421d81a22e442fe832d043a2c6433b80cf10823b2c36c85d909a5087610e80d117220cb425f824100be033c87a42418bfa00d4223844328360904020852f0dae103225fc5fd065a1b6410f421da3e203462fe8735006a0cb4381868f241a034411a8bf681a3087412986ff01a205b425f82b30b5e1b5c6d140d18dfe034402f82b321ea111436b94a48d1f14fc1cf45fd865a1c3c62d8ddf097f016487b4035865a0bac80982b10566255c06580c1051a094c02f80350e1a11243874035865a0bac15980c10562404c4ab80cb051a1bfc129805f0e6a00d42fe868f1c5e294c20d85b50c9e19f425f87170e3e1bbc64244bf91ae354419682eb0566032c809895701820a3415882530e6a00d438a807914a61bfc2da805f1722111403d841b0c9e1a843a986d50bb61a3c4bf8e2f097e17f23a9d0a11ed24f5238ac14b1b4e0dcc18746ff80ee01d403981228d1f0bac15980c12026255c284868f00ee01cc2c693a68d1f129465d428d865a0a322fed4bf0e6a0cb417582b30182032c80989570562294c5c8920d0a9a11149ea886b0b5e18c42ed40358e6a0cb417582b30182032c809895705620aec37f8035297e407c9ea4035865a0bac15980cb0562404c4ab80c10dfe094c02f90510e6a00d471785fd0d1e4f542da8a531fd2106c327867d0e2a0c3c19c871e8e2b482c2bd814a8dff0cb48ac831306be052a347c32d05d60acc06080cb2026255c9548e6d163241445c885af078610ec2ed8625004603c40a5830f0672419c32745fda952235c6a882eb065a404c4ab82b3018200d44bf87351c5e12fe05a85cf0dde12fa2e7c9e3187227c201acbb50a1233840ff80f507f200d427c44bf91aa20cc19682eb0566032c158851d024e0c4c9ea82531fd2017c22284410a2200fc25f452f865a0ac415988e527aa033c146d22722b1090619682e9043f19cc42041179efa033c52940378a02))) (q (q (ReplayFast.packedGroup 6 0x33c2711ce23137d407e3128dc0a02b0bb44334d158b32345462b4679a43e2fdc33c913e9bef19fc6fb5007834604ca802c40f22353f86a1b8a189c1b38344d14ba18cc60c8c81f45298d321a6c00640ff8c6614a45d084a50022366c28283db05c613cc27c819701fd3f6605a90fc974316b45d080729f9316c46338d31033225ae4b58588844302d41104ce1867633827dacadd00253e6e2ad89e29f1726b424489a89f0726fc24789c09eff27f42478a08978b277c5e289a29efb0d044e940b3816601ca07bc72d03321caa019c0f70065228645089ee9ed30ba4159428d865a3b2c18980a902be0a327afc965126201aa532c3db14c93c962d38849037617ca785c33d067e0c6493542698cda16b448782691c553a3e1a080131d1e3e72530c6c70b02129c89548718e1e2984386443f9656357c438800c84bb16ac17481d10a6e08a412e843e9e0f032c7924cb3894e2de221fc1d1208d00c6018843f09e613ec03d91ec88d314143188cb307c63d04234843e9e03451c28e4eeda70e2802769d11b28164422768c1990b11247e319891e9d4b2dac4d14e958c6630ea749c70b1d2a1c320bec21102f9390e0658e429ccf244c16c4e4385ba0aca715ced10e213866038854c9bf7031415b464798b619b48998ab3001205bc3234de9818a01ca6e0c6790bcd36f623a8588979b2f341584a7594ea0f7424184691cfd36c66d180c50276527c1874da385d6492a6cfc55718c5330e3188a6a8ba31744268478f93be2e244f7825b1412122430782e5057626e4084901f1986284c510878f1cce23825c4c2e51d3e07fc5c480148f1f2b9c42f883b150620d44048ba9141212247278a1b1312255448c89fd1c5e36cc87183911d761e044bd83d308fa0a9c3c7865f120d365e88d85e09b1b129c62f4d838e6e1b7a357c6110d024fe43574d1d933a271c4fb80dd0fad087603d821c99f3141425384f687631d041d8874299c30a7c8038e2c99971a546fd44f189e2332c668c5b114ef129c36344f180fa08dc6d3830d06ba0a242758a77056e0acc66886c709e2075425f85b50a0201747158957084d334636284a509462a8e3288657087a109a278c07d0d8e13e40ea84bf0b6a13c402e84271c5529de6d38237061a0d7427583630152522c24d8501129e29dc5514ccb99a20ac415993d5061a0c4c0c88ccb0019334616f8cd127aa0adc25386c70b6a01cc49080a9061e338400681991dd9338603d83730b062cac36c84f699a30c341898bdd032213ac00685830d322cac36c84f709f61b142358656999702a40af948b0296126c280857923a2473a253c4a7094a01ca5b9cb3d16e608ca49bc4df09c6155c49b4cc38c6218ac7c18a12997b454c15584cd191f11142674c7d86ba427261ec07b00fa0dc25b5c297035628247178e4f0b2a217c43488330eb23f3c60582f31f5914be31b82e90dbe14bc8d489ee8a5f0ba46cd89fd014e12b4243852f1c5e172c46986070f3d14be1748d9b13fa121c2568a21014e18dc5b5825b14362824a5f89a31d0206ac6c18595142621843088d510a5e12c25b5c8d31b36029c7408607a76618dc5b6927103ea069c0ca81cf06e2429c1448d970c0d14be5d58735187a0ba45108515095a366c4fb8ef1297e034c741899d05a606ac19c859516d614ba61ec59f0e6a30cc1748d51091212cc1d9801d0a2a30f46478e4f18f9323e4aa87ad01321d141528c7d814e277a61ecd51091212cc05a8989076a0eb400e8bab0fca366c4fe84df07a230f428889a3056a02ec0e188d10ed530f631b8d99081200fc67f4c338b3e0ecc1da801d194212243778b7d0cfe22943d693df0e2e06ec46a88331f9e146405084571c850816308865f040930861718d9a97bb0c4c186819106e5209633f910c889f36cc2c98133089e20923c7c74328a61e3c43f80e5101a43125b8cb7117ba30361b2836300192f765b8872f245216162c2800c95d7156c67b40c7818e01ca544caeb151201ca5e5cc21143113a650d89cd13724e1c4ef410185be07445dd8023172e040427486c6978f418468c4bbb85be008c03c81951a112bee2548afa86a71a2c1a98718967f3f246db4b358b4a3a92250c4a1093e01ca585c3dd077a100a580d0190bba176c0e983cd00bd2b1600681f91b612abe2d58627155b50a499240758c5201d23b3c5b10d261d9c87d4a7b80ee27fa538c55b12b519ee130867a94971be4513493f9426156c4ff4933a26a241247fc9270df51a5e34a86970019239625584a900e5227e71a871680ef187450140758b5647ca039c07300ee01d4006489d95ea36da09cc1390a71225e2b58a0691131bc437989fd110b01c44f8487393ae2714611899a90d7288c67d8a2490a727fc30f89ac909b284430f89b69083279430e89e89073274414f89be906f0b7474f482b83ae329a3fdc4891d111f5e8648abb21991f1e16d941917ee2e42075c36706d203ac00647678a42195a3a9c63528751d2601f8ea701ea323c0c68d8c8e3f01c438f86510c9e459c02e91168e3f01c43378671222e459c32b46ff81b20d1416246d5a40650aa353c71704ea1c6a347c6351709190e4e68ceb0b9a455c85645fd8b5a19b438585db088a2f1a1cfc9c7138618444e242cf92b22574372898085830da4006425793e653044ea42158c7a1cb423a872e815b) (ReplayFast.packedGroup 6 0x1b4c4558add14ae2ea45f090e3156a431467183d3231a116428683cb094224aa22cca0711562ea487183d3156a22cc6a988ad15ce123c4c2895113da11645f3496b8cda031451181fd1926042450389fb091e287c50c86170b6e272c4b589ed0d9622b445588b51a8a2b9c5d4875b29923dbc1dc8a51218a3c4c6d98f15101d25ae062866d0e7619640fe8c931b624e6c2d68dcd0cfa1cb41b0836912d537364fd8a1f1446286430b8dcd0d9622ac7fe8faf08f20f4428683cb0c6a100a6e6cffb267936c650f8a2314323144724458180fa01e42c485809b0315b40718ec2995727b437589e29927281c2ab89fa979736e45e54c55891e3f6a5f6c7171c264c1a546c015133929864d68dcd140123fea188a26908b1cdca3847e193ea18644d5463d835626822ead16f0205161e08089f688cf142c2674407867648ba1ccc9ed124e0e620c6ca1f13b226749a2922f140504064df89fb13ea3c744e840c5818a07f480c866f0cda19642d692cd0d8e121408094a9008206348a985870c62129c14384670a961cac6d88073073a0e8c80784070db211e415980b50fc218f42ea47e193f627c44f08bed1b6d18f638a8557135a278c50086451d8a30e22eac59310c217546a884b313d1175643088631aa22eac6a984b3295a19144d444678cde454c6f186310b5a1b1c0fe90190cda129c14385890a9611c42338db10fc2101a2c3c69b0d3218fc09183650619063631885ad259a52a40208101018a1b1c24281fd203219bc33686590baa063419c863d0b0e1414285884511fe176462a84068b0f010432c9163081a353c1d68587096224be4f689e3139e48bc4c94587906a354452b88c9238a24bc867418d8cde031408085870baa16b496694a900821b1c0fe90190cda1964546818d0db2389c530418d8dba51c43968505108a152c6de8193031a23fc15482ad02e123fe2ef83ad077e4a940398d511bf6232418b88ff21a12a362d692cd2952010406286c70e5e4984530c6d9094e458a2c3c5ad259a52a40208101018a1b1c33791510bb2129c2ea840707460fb470a85868bab120c23385878c7a4982143ca8d129e01ca080c5ad018a1b1c96686710cde0b7c2ea91511776008c057810100e64b441d3858706ce0a1c53045878472048c34c8656818b406433785ad1956454c968858705be30ac2ea82b3018a04025dcc56b24390f161e28a208c8b18646ca45878b5a32ac337915314ee4b440fe90190cda19645bc85870672356c7178c511772324c6c089cc8b0f356c717858718a21964187830d027604dc11b86450c7e01cc09183a308ee1be423c8f6a9d1f28544eb8a011362266c68ec2971d1d32ae33681fd0cb216b49668cab0baa4b346c18cab98a20b7c2e68f730b961be49dc88c9119e1f7c3ac91610cfe275c4e28cab136131e651389dd139627ec63c89a097732ee496f45cb9432433c6528fe0878b347450141fd8ce201c45c381fd1f260f142e541fd83fa3e4e4728c5e83fb16b4634866d00e22e1c18081fd143e289c51192c90eeb2d6450c41fd8b5a31a4038866d170e0c0480c86590eea07f41e593b69693289c50f936916913d467a880729d931cdc7644f6d83e603a25a4cb490e3139265ac8a26878b0f142d68a8d00e51b566f482b286030c044a989dc878b127421283c50da9182e243860a970f406409f86711c9219145c384ab8a762bec2558072970f406409f866f22a6369c6f18b87001939262d6909728192e1e9788b7896d3121c59b40e981d2003238ac4d50aae1c5496147678b6222ec3b34a5d902e0f623f0c3bf00e51c2650f86eb0e121c560388a028dcf03347fa40359eda235a00ad4bf13664ecc50a94a9141a185401a87e1138e1c541a1834506721b9c0388a03002a07841758a5d21660c5c6bf82b094bb1c4c4be8949119232845b18b7f08be453a38ac0350dce01c450186eb0fc2271c00a89b30a224ecc50a897d1292243417594a90dc62834307871522a645541598da314b91c56038805b08521c5418b82b30562297606093d524491c562cf81e10dfa232446787e519421d644b38ca916fe0df41bd845f03523e4a373d4a90fc20ff401a86f70e1228844d993b3142a271c0f0801512fa25244868a0d0b3e185443e86890d160bac3738b87140629745b48c152866392418b82b30562368c06093d50e2a01e45ee4e498912427c37e85711192336c69e4c15982a404a373c0350dee144439b86e694bb167c8648e4911ae0a8415187df19420b24a308b7e8fe3147428c8155071229723f0cc61141a0b9400a80350dee14449d98b970fc227dc5c390388fc30b94288883706c233c200ad04d144201c4501905118c228343f889f701ea1f8400a5051a76645843ee8b0f209a28840388a03006a276418e920e970f2e1c12d504d806a0bac38986f7208f14446784035a766287c82389f7236626cc64a8bb5006a1cd44ec8b8914421bc44e3829f209a15542ad807f140541365108a15138e0ff49d88ca514fd411e50f903f89aa14449d98a15295200d45e08a0d13b21cd42cf8a2125861bc470988d515b2096ca3c90398fe2280a534cbdf065e29a45fb870aa06b0cd415940f78b621a4c6338d311f9203dc1b18ac4a0671cd436e40ef81de4972415c62b07c62dbc304867d10552a860cc8aa0a05f033481a50258a16)) (q (ReplayFast.packedGroup 6 0x2c3c3aa850513a2155c5638f5d0e6a4f1a3aac8bf139e2f7c4c8825b13a612246ae88611aa212c41d688690eb2217c5878ca10f8a275c4ec81ab18f6277c00d86310b6e1b8c36e8b45172e452439a89a7137610244ee87f71eba18640f0829723060f4485987550aba08247af8f25064649da6aec8bf04b6274c4ec8bdf132206ac63d89df003618c447a89311a6a16542cd86dd0aba1cd44ee87f71aba20fc6a887591192435c8598b97064646244dd4d5d917e096c4e98bdf132206ac4e785950aae27442cd8479003618c424484b1075a39aa63dc55b1a5231ea5efd4a900352efe3188b84917f006c28588bf079618c48a48b8c8dc3325c4ef807118aa274a0c4d1f321fa04f62d78072803704f48d4801a827b006c2858bdf13222efc5ef899113b2275c4ea89a70c2a1b8403889d300361cd409e89dd1376486c0f088c905d61f146fc8c7f007206225efc9d913ae27544d386150dc201c44e981091aba1cd409e89dd1376486c71281e117bd357600d850b13ae1b845af89d9134e04244ea861500e2274c4dd81e1153e277490d8e2517bf2dcc46581c904d6414254fcbdf153e44ca40dc81b058d2fc616f90248dc3277c4ec86e113a6275c33f8bf10036127491a91d097e3006c4eb89bb24a2363c5f8899113a2325e8988d5c8dc327544ec89d713be156c377867f0e2e235c65088d91aa6236c3ad89d713be19fc3088c9f11ea259449885950b2606ac0d481a308f6264488e94bf0d62269c32f93e71105006e12d89d30036277c71a86e11322156c0d5859510ba2b745f64ab98ab61224308882511ae354461984b08dc3006c4ef89d713aa1b84a5f89a725ca2762370c6e100362e244dd46e18036277c4eb825b1c6a274c4ea88f5126227442b585110dc226ec1728d990dc6269c30789d917da19fc14b88d711b2236c6508d530eb64f9c95d86b320ca3af47e346e193ae273c12d89d30036277c2b58e3505762ebc37089dd297e420481f46e193be275447a8965192d17ae2ab80552435006e12d89d3139e006c4ee87f70912275c4ea859f11ea2594498905b0dc2276471294830c22336446488cb119a233c1d987e51942354c3ad8759154a34d45a289a7257617ac14b81c50d061a044dd81e117fa524455c8b7e9a6b144428289911a6a2742370c6e10a2214144c889d1290606ac2ab8f16a0b7006c12d89d3139e275c17489a713aa18544ee87f70912167c47a896512620bac16f89911376078482c8eff9192520a00dc9cf04b6274c4eb89d509122764308873511ea25944988c011782269c4c881ab052e3bfc3f28d510f8a391425984b1017602dc1d9801b120e410c32f81db20593bfe400886107023bfc2ca50599aa21f1466d8e450966437405d876aa0ab143c3714d8f946a096a2f4c6bf0bd20b1a63dce350ab62fb23fbc9dd060201c449347558aca15643aa89de82b711841378772827b01c44ea89d90c22080c14b815b0fee27747128927027a363c44983170fca2d2c59e8fd7038630ac4ed47f793b20a5c10187130576184447a896512621bdc39a89db1fae4aac45988b5116e075c0ef8d5316a61d6495d86b3193e197c23d8e6f0fee0ce41bb87f505a20b640ae82dd01a6043c4c8415b93b21a0434185eb13aa167c498896513b20aec38989db1fae22dc3ac87f7116a1d6c4568b0f0cfa0a5c03889d311ea486c63d91ad0cba197c35187f502b641cc83c859698f724c44b282bb0e263f5c45b87590fee0c5c45a875b03860ac416e899116a206ac63d47f7852e3a2c1c181790fed17ae33e820300e2274c2f289d50e6a277490d88c90fca2cf48e882df03861b1461585eb056937e628286e10dc627644ea8b45134e18544dd81e125ca277c39a89dd1c4a2dcc43b81c90d0641446fc84011f41414603889d313760a5c47a89311322486c46588cf1aa61d64826cd951fe648c281cc505168a010431583e3172e00c27aec9d513ba122425883ad215e1bac47a896512621bf437c824d02ba196421a80510bb620542d783b92952024c002918f1eba1fc2033c4890dd6147428c8e3b0266019c20850178176326a7fec0b501653fee36788ad161e2bdc21a8d189fc34f846b08a62989b0d2c6264fdb8d0e4f627d9c5672839000e5738003215d3ebe17085070e913e4e3de81ec9ed7187c14b8bfd20e639bc3b98bd51b293d2e4e1861d138d3c762d989209e2b01cc2684ec58e6a1cb26aac6e91aa92f960158be49caf4f7ca2947f180321fc2102c04f04093926389909e8c0f48d4303429b8e260a6a713c7132761325e6888fb2984f1afc80b46af8b3e1aba43bc59f10ed1e4e47187928ecf0aec61344938d261d9a1a9c6f106a50f3e25283ce87d71844249414f8d26325a064c0711cad01ce0648072827704ec0394141828201ca05fc0bf00e5030e0618072818303040394147828e01ca058c0b100e502ae0558072815302a403940af815e01ca049c09300e50046008814e829700440a541038022040a1b4c4a7106e03d40ff836906ce4a1494683eb03f63d2c0394e1587be141c27d4dfb94661b3430d89b29b9b4da433e92f888b332cc22c4db18aba41924b5c4890862351222cc66d018a288c22c89a103fa287c50c861719262d9222cc96b0cda031451181fd1926281c4fd848f143e286430b898512a2245480c81510cb2) (ReplayFast.packedGroup 6 0x16b406286310bba074c056801b0c86172c328867d2715231e12d91092645190e00d825b015a08ac29091671fd6172c18e864322c2280c62e87dc8c87314418e8643136219fc9c54643852e231c9e58642997b311c1d68593234a3d92638c631014e52c45b5c0a70c62254e2d68ee70cda206e88d85db22120f241df807d21fe42fa056c9b9015a18c451085ad0f3e27bc40d85db0bba0f241df89532952029c0e98bff201201044d1801b2236330c6f48b6b222e153c282803092a702b42d686311036176c1e48b7312a631849d992d11ee52dce47286c692a702b43cf89ef0b5a18c440d85db077e0f242ee81d300be37a45138953075a22842588d5111921bf418b854f19662f1240dc0ad0f3e18c432c80c50cda07f47648a271142314402086f908d223244fe8e2f175639ac67f479f8b5a18c47a7884489d3439490d40ad815a13a43c7d3b3207113a605693b309d20b7c46f90b889d302b49d98bc513fa16c43638679090a1e7c6b540ad9426286c2cf89b90f1e27340f080ad1036268c5b984e90b9a1f7c4008fad14412dce5b98a131436167c3c789cd13720784056881b0a0a029c678849b197a13c25b9ca131436167c3c789cd13720784056881b134618544c4891912aa27bc12d88a114122dcc00d80a7144e314482c88c921660c5c278481b8a0a0bac64a8d8f19e22b6405388a118e102b64dc878f139a286c0f08a130b3e02b46c78f7f1036029c638c01b16e7393c670481b85d6411a056c9fd13721e3c4e68a1b1426262448c895513462f1412d80ad144e288406e81e10c2a0a5c32d881b16e621dc44787fd03921a0c82640ad8a161e3c50d80a7015a0c5c9ce4bc5934627f44e68e2f1efe1e4c5e280a7144d1e3e5098a1b0b3e0b7c879878f144e409467889ef19fa096c4a98511206238bc63889a28f1f43cc4dc80a71442006c8e8878f0a1614444f7825b1d491e3e16f86e309421e3a49dc86110d22eac3ac90e31f92431449d93d08f1f029c00d8a21137227bc12d878f1d4943ce25391d0a1e3110420250e5a3ca232240dcaa914ae2ea41f5881aa17316c47a24953a172254a2b6c0cd0ad92f8e5f186fca1a3030c2664f4585be3d12867c073056d42fe328865508de109a1aec30d06be0d7400650b992ae3142854c0db01ae291a84fc3171d3503ae075913ca13b20441dc4c079756301a84dc07d00f21624a205097a30a26844f6858f10c221a46a88759187202d42a783171d3626dc846c0eb24e132d665a8f64a0f3358c5508ec4980f138483c8c0688e311c46b14b6f80e60aca586c5b300e6238208ccb0d16de366c08c5083a746433255dcc4d157645f2817c5b300e52a465ab8ae715221712092c2eb0a1e0494817485997062162813d3691431216624e86c71512051c63e8539204e003498f8858a10303d40114e7d8c4a39f283ec0b517c541ee39b830897c70c5c2a74a8b9516369c29a853908da0032545c14515152c9e3178be28adb0ad40e98b27056515a62b4856d1a79328e4128ca316f933ce2088518974718bc5bd46799746255a264c6ef0d0a15bc679433397ee0ccc5fb81d3056e2fdc0e985491632132483d45d18cf217445fb853f0e06074c71582b720f704f42f045d189422e4458c8677019e3ddc2e886c69cf3155c73c90c4a0e3197c52a506d8d9e2722557cee10a0e03cc55784f2a0d71cac39683630b09419e4ab801aa0cb129c65d80c0a0c3057c58847798d061de282dc9cb143226dc2cf93a4a0a30a24998503f891e45c27a2c6c711c2448405592591e89407e3168b7a9f93123c2b680db09c13f1e2c2906b0ba600327e1c2e7205d37561a58dd49f1b0c9458a4f5f8be609cc2f64f5d85ba404a768d1810df90bd62ab88ad115622d45878ba90eb61bf412682f48b0b160c2c242f59066123c2708cb90b2a4fac424851d02ee02745f982f5250d38962478a3e95bf1b3c56f910c9b4b15f42bc800c9a6b32945e74cb78f523f52077c4a709f213cc07980ef155915d62ba91a298132b9c5284b8b9192230c5a58add0d9e1c6c2ad8a0496234ddc0c7814a958f164c2ca843318111b8634086a31f863e32344cb8b0d1242a22b8c57106961c6a19ac3d121c5006e00d862b066a2c444ee87f71c4a1be4466875b0dc2274c7688d350dc51b8603889df158e2c444ee87f7066a389437c88cd0eb6232400d86e1137646144c889cf196e14146d289d09623006c58889d31ea323945394b1180363b442d88b109da31b8416f89ba96232b1c4e784890a2a006c37089bb230a264431586e30dbe141439a8e2f066a006c31586e113762b1c4e781ab0b2a218416f8d5128d62c4425943358dc226ec00d85ab066a006c31586e113762e5c00d862b1da2277c03889d30fee27742d58ac7139e141469a89d11e4b082c42f4cb78e6e32da53ac7350dab51247e4433598c2189480f82df23e6330c020805b066a29d436a4ed18dc226ec00d86250e2639ae39b93c69bf311b476846e19bf21b8481c801a8dc337e44c886e113a137e69d9801a9abb16ac312850b09424462674c5b11ea12b1e00d93b3158d2f7e1a2819f07012b1e5ef9149158e26ec4c8801b0dc200dc4e84bdf91be006a563cef7003522fe2e1803b0eab33a443a401b803618c445f825b13a6273c2db8bdf132206ac63d89df1aba218442f8d511756)))) (q (q (q (ReplayFast.packedGroup 6 0x165c7c793fe96bf25f430f828f0b62021c0418a371166354c58f82799f7e09e41064b4798562582147c28f0c562602147c045008e018403180650086189c996860f168e22cc58f828e968f0114023806100c6019402186271fae4cb2147cedf03860a3c4be82b7062e28dc5a38fe4851f183c76f8627008a011c030806300ca010c99680b50c1e020c04286d1115a22d45738b53022a25640668969051e16fc25c428f8c1e021c044828f12f92d562d8927a95a3281c6e989fa91df187451045e78b5a179a0edcf9503b62dfc22f83d68a5f23bc2ca40ad95a214bc57280ac95a318dc056452f8a1602b431b85050a2214bc83d825b1cd62f12550d37709f9299e2cf89f2948f25344888a4694bf50a45504a5580e224f21c5c38b1db110b61c685191eca10b44b7845707723a741ec4a4b894e3b8a49fc75d0ebe1e8c3a1842f086a3f5425b49199f56297c63f48f38e6e39a2463c1cf056a22864a78072909f0084006468fa0120adc05a8b94875311ec2ac85928537128427f8fa11f0e133c495804100e6017c1ed90f0851f1b2c56886b482c728945108163051e0a6c509884f07520f2c57a89ef144e36dc5258a090d7235142d681fd0d1d0ea65098a2707522892427ca13144e28941d683a98d9e22b45878db71412213c2d681fd0bb50a6e5108163051e289c512861d0d9e22b445988b5116e2b9c5878d5316a61d6c3ac8cd71b6e277c504829b148623cc38086b903860c5c19283a913de4df425943a9875a262448c8955266e268c15b81ab16ca02d42cd8555183a043c2189245030a017488e93fc8537289c51286cf115a2d5c30e83a8851f058c5108a270cb6284c2d686630cc21964512829b051e1a3c36588ad15ce213c2ed83ad18d24afa427c62700dd0a3e4f78a13144e262448c8a0918a22284147868f8c1e188c7fc89b8851f1b2c58a8d45115a0c741928ae710662fcc3b590af0f46204c147429b944e196c50986630cc219645128989123225541e58f290d1e2e142f08a1b1372183c03781c314660a5c5048c51116622d458a8d53163e1d6c19282090dc2077c7fb847b1106157456341638e72058c3238a1282c71ce40b18a9f13dd058e5128a210c3a058c4ef8c451c9e28244c4891912aa1b2c24488ad116622ac45a8d4515ce20cc549875b076612cc2ef829b0d7e0a9c95180070e821e0c40e8db117f6155c2ac88c708ba2914539884e918f129c717484f9ebe286a22ec3d708ae117428c429b944228940b189df188a393c504861d09121b2c4568ae7096622ac5d488331092167453b8a09123227f471790e31e260a6a2efc5a3054a1e0214dc96f0a31058e39c80250e7239dc53488a113de28942ef8a211426187436588ad15ce12cc14d80b51156295c4598d53106628244c4895502c6026405b80970f02414c4d1851d0b3e0cb415982dd05ce15742ac89cd2842418c8ce429b82a20cb46ef41639cee29a44508a130c3a27bc14d86cd115a22dc57387591c8a326c05a88c7062e1c344388163062e0bc437b898912321fd47658b31048a12fc19c838125ee213a463c8a113de326c05a861d0d9a22dc3ac88ad16ae35144c4891912aa0cb4765870d10e2070c32c816314aa2cc42d18339201640b22efc7390c8d0a6e9fa870a83a71d343b587a90e8a0e247ea413991ca05bc0b58139084a02ca058c5ad177d02060c580ad0e6e2d5404085051d9a32545af825f15de177c5ad8e0d277a0d1c0d58d5481032d5439b86dd031602b471780b11cd63994307862b1c1a2bbc04088c7035602d478b8be3127d02c65aa8e2f0dba062c05680b10c5625e4040938516b6231c64b8e49016a383418b82eb056502c65aa8e2f031602b414d93b30162074a14dcaef12f24ef45ad8c9711ae236c7068d5117561d6c2888cbc81632d5471786dd031602b49d98d2716e64ecc693897f1c5e1b7405685b10d8e02c481d867d07a20a6c7f38bac816316c4301860507ba02c40fc8da7046e0cac5334b739b9e520a5aacf5104b50f1638b83c50e3121f636e89a111fe272c4fd871901ba235c1f987df140e308c8334081815a1b7400a8a1f1f62006c43e867d16aa13c418b832b1c920b7c04091d127aa1b145334b5595de096c5018489142a28342cf8a1f002a1b74056897903a60b7ca4d908290fb287c0568fb1003628544d98a0d0c2a005438b887d19f6235c5ad83171942153c2788b6303ae3fba520d3e70d160d248b9417f9a322cfc46188090a3a196c68c88c315ba23246a887170e361a9c342817f148a2084520842d07661042520d145096e025c779493f922a26dc5088a1f140e28648138bcb0912167c46b88d511b21f946a88ca10f5a30cc4198d5316aa422c7ca84b70a3a146464f81c9071e115c04c8fa28bbf24fc2ef855b1b72344450048c792f238bc5208d0b12fe235458788d71aa212cc4f689e32436279236ecc5112ae0c022efc55b1405172e4ce89c7184627da1e2cbb91909074e1fe83c4831718c46388e6b2952010405685ad03a61cdc23486dd0dbe190c2a585cb00361b1c76e83dd07de0ab405885db0bbe40641548da7061e05c40c580e88b97356c2e5946e8c8716b45b945cb8dd238bc4bf90c3130d0ab62d682ad1bd240642ee41d38b5a031431885dd0bb6074c46383c900be0efc10e85cb22a604ec18745cb98e2) (ReplayFast.packedGroup 6 0xee440788150eca00ec2018f9515821cf40f08095137e43144e04403934a26ac4d680430aae0e447e78f1314921adc2f743c5826e485a176c365061e0c3414781410b6a04dc529864f1bc61c3439a867d046a063c0938daf00e205cc5028711142e2874529805f0b6a0e145fb8441088a27ac36384a7074627e416782ed1392022416c82d30a261cc410b840285db010c2ab84891222253402f842905da283c2cf8d7707aa0f141f58b63148a2a5c41084e10822210c419851a878b010c2ab848910f221fc6508ae710661d6c449851b1d7a2f9c2088be917a90bb653585e10c6a070c4da829703c222bc10486b70f8620cc7e742cf8c1e176c515428f846a050409b841b00bd046603c807b06ba2f72044c2d905a60b844894087912e27ea042c8270821020e1e289572159018e03182ed11a5018e31685b10d26019480f804500e2020c03189fb140e31544e540638c5a1a4c2d8901f0c060f4430281d7008a01940388063010a27c465789c10d8e021c2428c071191021e50192cd0df2196c4ff4085810618b434985b1203e180c1e8860503ae0114032807100c602147c18e230356165442f8b0f106614642078db70cb2053a042c0830c5a16c45eb804518aa021461785551b5e0ce40748365245e006a042cc550c5a217c58782e913ee47cc90d89f2810718b434985b1203e180c022806500e226544d08997091e0f44316914b151a24dc4218b0f243626641fb825c80c7018c4cb86eb1341018e03189fb1926272c06e894680cb180c238907880c71aec35c86eb13e232bc4e08757126d018650389cb134231544fd404780ba1482022c5b10d263d8a00bc043002e00a453140438cf2260408c806112e2096c02189851c8e011c147896d01062574471804480c3011c0218985051e25b433c89810106257404280890a2a1bac24788951a2a165c4b0886110be3544587923512d21bf483e8a50808f256433c8981010652fc4ae4043823219e44c0804312e2011c6c78958808f0a3c4b686791302010c1678e470106257464b8045a46a2582021c2cf0cf22604041895d0086262439a948c80870b3c33c898112fa0184031804500ca010c02381191316020c4ae80870c22142c2b98974810f0a3c4b6806100c601140328043008e04644c580870112355a167c28f12da0b3c33c8981014e046412d8971010625740428c5518f625844c4873522b50b3e33c8981014e046412d89710106021463d8777059d0a3e33c8981010625741748b4682330a3c5ae811912d12d7633c88df13010466041895d051e04640428089168e25b444a859910c221a45d587591de24ffc0698347249225825a3c08312ba19e46cd89808233020c4ae8679130218b44c48119130a1cd461d411982320a3e33c898101060ba44ae411992fa391c33c898113121bac041895d0c5a1a4c075811912c225b462a828f12b2196ca4e8974955f129c1f18aae95970ccc26883cd20120ada4b2c1d10561226609d805e8cf319e436748958aae1584723411396ba044a3cfc2db0c6a062213cc63523e5020e041898100c2018c02280650086011c13c898b0c361b3433cc67911691dde39a89888107020c4c2877713121cd4038806100c601140328043008e09e44c5897d0c32021c04280890f3e19f47628d630aaa226444a86590e1a3a4c02e8a9b0ca60c148c84899810626143bb8989111f1cd454f479f80c2018c02280650086011c13c898b12fa18647df867911311dde10187130eee25d43cf818a8eef0184031804500ca010c02382791316020c4c2897d0cfe18647df888f15ba224c650859f16fa32a40eb8961014e3fac4b283390de21c62041c06100c601140328043008e09e44c5897d0c32020c4b6897d0dee0184031804500ca010c023898b0eee25c4723807104b6344442289748eef021c04280890dd6155c44a85970cb2196c42f89750b5a18c45df820b12d1020e3bb87c5010625f40308063008a0194021804704f2262c56589891a22381c4ba408380c2018c02280650086011c13c898b12fa1864043808305be08340f0896095971c4c723897d27d6217c4318b0f1aa6486c4ba87770f8a25f40308063008a0194021804704f2262c30c86311596070c76f477792fa0184031804500ca010c02382791316186404380850112200443088930d6619f433f89890b2e15543bb8732959725f404380891b761ad24a9cfeb03f601f413f835c8cf31d6c9f54643877a132a147cf9f27d509e614785b104f22604321897512fa021c044862312a623ec0e188b30bba354c6be464384f22d7c4c0427984f226142d8808700ca018c030804700860224022897d1596190c996865b0d6a2244587947b2436259433c89708c8709e44c2828f040616c43214acb84f22614147897d0b62080c30f89750c874ecc020846912da35744b4864312e24fac3758f2492a7188c47d8acb1dbd09e613c89750b620a3c33685db075a2d1c4c0852d17220ccc4b48af71b1a25b2296cee712a614b45ff4b478b6219b42ed8ee7014e52c4769427996be26044be861f010e0214053896504f20e047f28341062e2d1c7234279851e16c404380831002200c3e28d5304f12d1e0538965010e02140448b730cb21ad4449889b0f8a1d6476f838103860cec5a34b73814e259404280890e1a1cd4056855b0682)) (q (ReplayFast.packedGroup 6 0xfc24c4c00b16c126160058e6e9303002c5f340a38086002c051476980861da24bec00b184925d60218be492e3010c72b466b808619aa4b6c00b19b525a600580432239258e00592a292c3002c865495d8086002c8c649598016010c69f49558016010c77749518086002c9f4434f8086002c1a7412b8016010c095494d801641221aac04300160d524a5c04300163612094c00b008604a23fac0430fe925260059138928b010c00590e89283002c4b149078086002c483493d8016309a49cc04300163fc249ac04314dd24c60218fdc925b002c758492980163bca492c04300163b52471c043001639ea458c00b00863ba2441c00b1105225e00580431c991d2e005874a800f002c003474780161d1a3a0c00b0e81225600580431d311d1600587448e7b002c39e48478016010c52248258016010c69e47738086002c3b9474f8016010c3a7476d8016010c3b6406b8016010c035474d80861d323b7c0430edd014602180508ed7010c3b5474380861d0a3fbc04317e51e5e0218a6c8eef010c54b47658086292208bc53f022e4b722cbca0f142e167c2cb4731a0b628422cbc597142d19e67bf8e808c032a346cf89f68beb1cb418a81931b79178e01282808b2f276c4da94a31391139651e89da88c34dbc50d441f8c5e16c47b6428185021fda1acc61b142908be35e8c1b1f1505fe060943d023d044e021800b0fd20a7c527895b06a23a1c82e835908c23934035809b0f9e08ba088c1dd03d226c2037c81d07b101b64d5862313ed00d64fd883d13d900be17e830302ae3c82016c9a90c4627a2015c489193500a6021800b09121ba432d817e8017002c01580288017002c5398944805700bc4a69219090a00d2014c02f129a002c4a2893500da24a436788ab1752107c014892d03ea0b6c5b680fd07c62d52014c02f129a00a44aa86cf1156295c016802a80db00bc4a6806d0c462522036c02f129a1b344598b1f0cf100ae0158c0e805301b449c800b128a0f8c088806f005225042d58627207500a649a802f129a01bc4948111125a01c449e8489005a00a40158fd70c4222b44558ac115ce295c0e184b109660b1c2df80b50d760a7c4988ecb19ea2542088c06f125201b449c802f129a002c4a2811112823f5c016802f129a01bc494802900da24e400589450222250431088b3163e044a088c3e30b563d04313869d0c12180499240ef8c5e0f8c28380ee80df01b449c800b253a2512036c4d5126a00bc4a68aff083d00be0888ba900da24e4015802f09ca43142b0806e82231e5c0058945005200ac9d9859680df29544aa406d8016251481c800b27662512005c11100de002c49c85e300da250430a88b11251178e0058939022201bc2f2802d005e1cc42ce859f128203142f185f50cfa1d244aa867f12911d26396872b21c21612398c00b1272044403788b127be220449487c90cf300b401481128bc722043e4811100de00b40148e951252044e63f89488223044c492894d001624e4088895500de00b40178ad712821b3c2f1843f1259178e2f282bb0bc6183c30d8929007e252a089c94d005200ac0d581128bc700b40158678822300b4088892d00561cc2088c00b1272129c088800b1272141c2f1892905c21d22088c1111252178e30d86d111662a4c2f189488223249436788b516a600b4014802b005e2b5c0888fd9128101be037806d12811d5e2d786c680df01bc4a6802d005e2b5a398c34716060b2233cc8b311562a4c52b91ef27bd17de1e5813d099d178e016802f0c2e4e0a037c94900de25540368941005a344433f8b7d12a22a4c05388d91a8e24c2037c06d128200b401780710e6a24f44a889490c22337c90d406d801632cc49c400b805600bc036893d091e002c037855709ce2eac43089490c2218644a08929293a17da2cbceab124901be4a6806d127a123c01ac02b005e424a004c1d10012178a005c06d127a123c2f2802d005600bc2cb894d006a25442ab84e71086211c4198a9316fe17cc2fa89410b3a19f406286eb001500d62cb894d00de2524036893d091e1354015802f0e6a25547178035104901be036893d091e01bc016802b005e17f44a0859f1ae9165e036893d091e165a036c07112aa158433c884717562a4c46b806d129117de637892480db00b4017867f00da17da33cc07112aa1584015802f09c901be4a4802f005a183c037894116fe2a4c46c859f1d1a1ae4247893d00e23bac4aa406f80de18c44a6406f8bca1b24037893d091e183c2cbc6d118ca3eda2b9c2a11b1511c61c48e3888831b147a2440397f2008a1e2c4df13e10bb60fa927105b62db46568f1d05650a0649386f3140d08664f98999180a270a044c365061a08d4187813700be10a40a085b5070a0a3c0c781271bc636bc038817314a6193c386867d0e6a0bb41e28bf70882111436382cf090a129c36588ad115622d44198ba90eb6022450a8a0113ea0ea42ab90e307b23bec28d408980860b3c36384a70d9622ac5d48a5711662a4c4568833090a0c3c093821911f2278c4f0855721c62d9428e89930d6e02242f7834d1379086616786c7094e1b2c4558ba911662a4c456883315ce12141868235061e049c14084b1096602d476582b30806086416c82db12250866289821905dd100e05a81c3003a1b1c25382cf0212022497b81d50b6e) (ReplayFast.packedGroup 6 0x433a2b1c2970cb6224444d8b0f0eb251ec37d8f9d00360c5c19c830d129e0a1c039823518d10ffe11a90f485ef015407f88531405057e32d82972161052e15982b127aa0c4c08c948b02be052c060425d815a09741ff8c5084bb280c17b89e3015a03fc4ff825d140e34444798a0088d31a14423425d814e02b47be801b04ba270402a89ad052e03fc42989ff120211a4500867f1482351c46c88dd1aa61d649cf86b30cbe2612234c2f71dee278a12ec055015a0aec12e83470b620bdc4f184690ffa2b7438d8f710d8d11a602a89ad1f5a4ecc4cb42f7815a11a417b83ff814e38d217bc0ad08d2280c17b89c1095a0154053801b0ac625fc1ff93b31959158e17b89c1015a11a4053801b06a20a7c5018055195a16c49d9882b132e27c47178c6288d312b402a808085ef0bdc8bb82f7015a029c5c480a70036280c1ffc99700aa26b41a08fad0ffa2b7481c938914010bde71789f1015a03fc4ff82f714020ffc5038d1114050ffe5008a030cfe01544d680ff13fe185405382df1c6a2fb457c857285ef4614256805501fe42e206dc7611049015602a91a913c5015602a94bf132d015602a8a07014e0ba406d830921421cd405685050c0e27c464b89c081b70ba417b80db00aa281c26a8e2f0e6a300206dca0100aa281c053801b01b6235c60087351c2602b206dca0301fe27fc17480db05ef366c4f840db99422eac6a887e50c22167c4808487188e30e47618e45157a0ecc05a80b70176036c15a89710386234202ac4ad01fe27fc5a2850513e225fc02a8a0305ee28042cf83ff264e31bc7c889c110c2006c1b08bab1a362c8a1ffc6110cb606ac480856307fe218444988c90b362d7c84c901b064a220a1ffc55f0ac618442cf865b021224043f28d51175632846c48aa5279a30e41d981c3016a02dc05d92ff12e2270449b81c707d624d217bc06300ab2d1428289f101fe27fc0568e2f1406196c02a8d188453470c38c420b86ae3eea07fc6c90c6252a4114804101fe21941e58b8c81ff1ca411494a9008218c410586d901fe0eb4117c5ad1eb503fe480872901fe02b439a8a07140652a44cb8229135a278c10582df13820ffc36c8297008206ac31892a5096212e423480310d7202ec50083d10c3208bc43c887f11022c3c3ad875905ee1bf21ffc297035620fc573875910be3a6c7f982f797be460c2cd83231105082e07f80ad13c61ca439a8631140e32c44f885ad05ee2b9c1058a51188e0a0405a83ad0bb60acc195901885ef18c465889f101fe02b4a5489970e521cd411489ad14060a5c0d58a0712021ffc42f8e9b1fe63eb42cd8c6f1b660c5c18e83230672220c2aa801b230636bc4a989c0845318c45a281d104520ffc847427b8cfa41da12eca010cfe26b430c89c1190a078453087210e3103fe39480ff0e261cda114c1d10c660ba4112822904f609748838c2b05ed03fe48f80a71efa38d407f89f116ea23743ac8a03135a3eb4a54899681ff1c4c07f818b09360ccc7aa47299a46265c6338729015a2c2464b89f098cf27046ce87291979291e0578b7890af3eb430c8a470ff91ca62d68cc3018a215c21f8c5d18ce36f43948197164531761b58c5c90af330c4e08b0910ad330e2d6862514bf297c698485793e2191c5038a0119861cac3978a030d322f941b2801b063a215c72e8997296e26b2661c55513e251c469189e3264e265a633c72d1bf2193a52fca5f18cd32f6a38818a995b0a7c1a88a6098bb357c3958c5d0e5d31a62d690f484ef05b481a41bf837606fc13b4ac78d821aec5548ba9158d3196028881498bb309c34c82c0988b4d3c011446580e62eec88844098796102420684652316403c88c456d8a1e0bac2b64bd597aa1042613cf7506e12b662858ad917813096827858c980b03345fb87071809306e25f82b6978b07845e24c0f89363e02603c05d1be92c062d68b00980b0b9c94a447386c211cc5bb4bff80e613325fdc1d714f915b6250856c97e7128462f47158e2a27da5f3c9ff1bde270a5f2c589001a4b9c3974121819a0b9c286803f285a48040904be38b66530a5ebc86f108d23de5eb861f11ed2f5e4d9861514292f564108846978b2f84652905683130b6c0c442c186ce0b025dfc5ad1b2d0abe15785e0977331bc4cc4bad92d20e045248382972b068c4b44b858a1a134a5b9d15913a52d862d592788a6316bc0604329a28233d209cc145027214c403882350652046209cc49d0332065c9aa8f49028a0c3c800841d0272017a2b9c2d505a6075c2b94b5f8d063a8a5aec8e5028e14e25a3c9f9257a155c0388a04960706a40d18fa50fed2bfe6d5893517012b1ea2d84e290e721cc4fa4ac1942a167c5064a979b96279a533ca6713e915ce19c8572948f2aa452b8acc90f71dcc3fb472191ae1afc43d45738e422d8a005c00b0ae5010e0218a468cd3010c334493f808624fa48cc0431231074e005804303a515a600580430ad124ee021893a94df002c02190a88dc3010c00586e094db002c0218ac68ef3002c021877882b7010c005815a94c7010c0058f6a94ab010c0058fe08fe3002c02187f08007010c001420580860812437c04310dd29260058f0a948b010c5ea43b18086002c1d842238016010c111445b8016010c22d4a3d8086002c8ce498b8016010c816434d80860d321f8c00b0086))) (q (q (ReplayFast.packedGroup 6 0x272c00d8f0306763f3233dc4f1151e0c5c1c18801094e238465091cd15da17ca31fc9a1136e272c50c8a110b3e32a4398888113ba1d6484f84f08b0f18dc4db84a51396287c14b862b1432078436b85871782268431e863f0cfa1a6c42b858521b118fe396906b06723f347814587894a01c41758060894b18ac2c384a50dae18dc31885810c3f474430f85f503f6130a30fd1d10d8a4f540fd8feb0e4a195c328843d0cf517d6362807118560ad40b592eb290a0cdc8a8869904aa201c32a45878c5618dc31890f2894b10fc3158637094a27741b0836b0e5a17d423a863f0c9229e473344a58c56399450c89fb134201c402a848f0c7a18dc4db863114222454379858f073721742ef893a84870f9c94f417d8b5e129436341498b5e0e6c2ed407f80fe23244498801048605f42c38e2f0e2a0a5c02a86eb0aaa21c42ae8559243623f473086f90dfa198c3308325078205243fb87431c46062c3f087730ef21f4c8c1407f8b0e01542ab807e829316b431286931b5e052473f8d651bca445c45d865722ce493c0fc407f80fe161c717871504861ffc34987e11c7a19f402a85590aba187c2db8ca10f8a05f414b86eb100a0c8c1e08e2303c236ac1a18209039a1ec44234805852e4ccc60594a9132901fe2c38e2f0ffe1a6c34c800d00fe1c5412186930fc238f4392867d19421f7c0be80550dd62b34711857b078226549998e9a8fff161c30f85ad1c5e32843ef8715048605f42aa8733067220141e087ff1c4635040c592931ac920162c38e2f0e2a090c0be80550dd615543998339052e4ccc1bd47ff8b0e38bc38a824302fa01542aa87330672187c6a88297062e1ffc0d5899505d615b415989e1016a29423ffc3810ffe2014587875b1b6e18ce351859a8c3f161c717824302fa1c5414b80550dd61554730865b0c3e1be446588cf1aa61d6465f8d950cfa1ccc19c93a08a9f0f2c2858f5a848722142c382431cc218cc2d680c51ff111762d680c50bb9090e442818b0b0e015412181c30aae13a44fb437f86fe153a1e0c317063a153c00d837f86c22ddc8308b228487161c02a8557110a062c2cf85b70406161c02a86eb1c5e1bdc2aa89f70aba156412c865b0c2213a446488cb11861f946508d530fce20245af88250f662adc1218e2318564bfc18b816b06fe072c00281b7237e06d41e0867d0be2135c22e43c1a49e1ccc00d833905f90dfe37b823b2336517419b42438b0e01542ac855d1c5e27dc32d8885031618442db86f704b2232c6a98b5f104a1ecc4678759119232843ef87e509d2167c1018555117219f4399833907820c8c12186b50b220dfa1e0ce03078122e62f7919b205122162c380631c5d211631680ea8b0f01fc37b80710e6d145e12d849d298d0fbe66b87cb1192145c3d6418b90e227d20bec871135502c63a58f9280ff155403f80b11a6238ba058c07f10e21c540c5801b0b0e01c4056817d258e0d0418e86ed23c6057c4ca9015135501fe43886f700fe38bc4bc80b104b501fe4388715031601fc37b855518ba30ec080417d83fa39f45b08ac302fa465a058c1fd0161062e03f818b157e255a0c5c555108905f62d6888500e202c412d818b07de05f2442c5551171161e32c807f0aaa1c5432d887113e6161c2d685dd0bb6221445cce2f0e56446c34c9108910b006c37b8071016202b412d8ec91b8521c62b08557015a01c402a45878aaa27cc2c3884590e238ba2c3cd1f12ad01fe2c38e2f0aaa2114315807e908b02b42b08e2f0dee255c31589790dee21122c3c88500e201542ab85550dee18ac31b8c5d0b0d22162aa88718e5e1cac1b2869917c9219630d82230da1214e7278e3513bd0f961f28d9090571b1426647d985c203b416a4729807e0b9c7838fc28e1f1dbc3ec425993f627cc4fb897924362212113c007102908961128259044d158e2ad85551c62278c4cb8ea913810bde1918a4d118903fe02a86cb1409015612e82f7140e1cd454f8a0300aa26b414b825d05ee281c39a80ff0e1e21c40b680a70a9e0acc00d89c105d60cec4cb8f9d169e20044f887df28923bb207fc2f7140e03fc339900881ff0c5c5018055135a0a5c12e82f7140e1cd407f8e931536053c50080a71782006c45c89c1088311048e842f78dee280c02a89ad01fe0a5c2b182810e52265c17b8c0b1f3a0c5c19c830f061a4f5415b88a129150bde2b186b90d6e280c07f89ff0cb60bdc40087ff0fca354458785c3038620ac4f18701270212ca415ca0300aa26b417b80ff13fe196c4018d531b2a11f440087e50ffe2c3c48086d90e011ca641587290ac61adc50180ff13fe196c17b87e50b86070c1758a308e5320ac6a8872890571bdc2b18281140603fc4ff865b04ba01544d6890111921c0418b82eb27660ac450093d512c23fb44e047298ac61adc50180ff13fe196c17b87e50b86070c175882a8ac7280c02a89ad052e03fc4ff865b05ee240437c88cb119a233c6a9875b0eb231246ca847d0e52158c4cb472998de1ca47f98f9d06461d0c13a89408ac7280c07f89ff0cb6158c37c88c90fca0bac4698a01167a070c6a8882b856a02d483285ce8ac7015407f8563019a0bac470456380aa26b407f89ff14060a5c32d82f71202265c2b18d9508fa1ca47f186d88e53392c37d46d9929e12b418b8323064a1dac4098d210386) (ReplayFast.packedGroup 6 0xed400387410d5e209c423855d08222cfa3abcfab0a320e2463283b88c7f2f9c4f94063881a18ac075806289b70d8439386d481d718fc8c280ea86ff44542c240eb8c7e334431f840d00e2015437580eb21661be418b865909b630ac1bf90ff0d263b3a075c8cd0eb601fc617859308f21034464863f00e201542448d5109620eb45d58f6507a218ac07591e08e4728a425846e58dd6122485988c9118623346a888090eb612c428c83a9299219ee1c48e588c7f18fc2068071078118fe31f807f081a01c402a90b3119a1d6c33d86dd98de2a3233dc40d00e2015431f807f0dd6122485988c310121464466875b1192354425883a929920e2430f881f0f0518fe282863f1b3243ca31fd1b105be129c3ab8c448c3f122446488c3119a3544404875b096614746378ebd012e02f22c7c09702aa04ca2c3c96d1049103620686f7095a020222dc3171cd9103637b941e87e709fc0fd406380c610320d0c55b1a52256a0b2cf8f1f59021e0b281b080c3068403080812362021a12ec59f160d021e0d0808712ae096c0309329259209747648c7884bb0fcc04040df90862eac57388d7188e12cc1d9845a810f0184513808713f6037c030825d144e068436e8baf221a272c8138acf010112d60a0830e81bf27ec50f806101be289c46b88d91756354c56884b50d0a0f542288a190b0e26dc4268d868b0f06840308a27159e52fc43e44b581be28440d089ed13f6018412e88d71aa215cc36e9329144e021c2938bab15a20f4446d875b11b2354c3f28a1f122a12d43a1865f0b0e28643158dad197e26dc2ca87370dca18f225ac0df142206844f689fb00c2097446b8d510ae61b749948a27010e149c5d58ad111b2354c3f28819096a161c3f683d88b0f287c513891526d208146514573876a311a293c8d51066235c6a884b302aa147225ac9fb00c2097451388d71756433406988dd0eb2236404381a12652287c36e89ed01be284448a87f7096a268429389cb11fe0384071894d12d208b43fa837a896b1fdc6a88abb01ae25a4423894d0d0e0d243d681bf131612d408583808a4f01840d086dd01be2844172852727662862293ca1f144e4da43088572894b15c4353884687e7096c171873710cd068603088f30341097e69a8e86834346a44db806101be28445138a1904be31445208a1f04ba18442cf90270342268448a85271b523e5425289fb2806403453783f28a4f2a4c46c8bca894b126c0308a2701be142c0d091a9136e287c14b93850082097c6288a111432184481383d11a9a155438b88d91aa61acc23c894326a1097e030825f0e6e523212fc0610a16068428b825e8343068403087372089068603081a105ca40920d0d3b301be0184682412d85d6415206fc06101be1cdc58440df81be18c40308e6a81bf52a46ad806180e204b40d080df295201820d0ccb30259037e06f8d73025a31840d080df094a142c91a8041081112960968c6113f606840388c930c7a27b42c788611aa22eac16f8a511d8602d4069817fa1fa008a096c0df025a35cc06f812d0e46037c0d0812d153a26844fd8a1900e2015424785810c7a287c2528681142224544f6858f10c221a46a88bab0eb24f1c16f8a511c8a437c30f80b5017625a48898f68825b272c29389a102fe1414096417f81be2b940d080df0a4e268450c89cb1422287c3088071136e010403081e1006205fc1e884f116fe0c5c64688808a4f037c5c744a581be12945c789a0894b287c2528527021206845088a190c2218fc06f91ae8a4f272c096c12d13f5129650881a11432287c308859f01be01c402a84a50cbe19742938587153a268433d87238a162e5a33dc9fb192624544f68d7707aa0f4c63788611aa22eac6508a5121be02ec05b89708b0f037c6b9452781be01c402a848f1ae627ea252c1a11422286450f86110b3e1c4c29385050a1633f4252452781be2e5a252c1a1143227ec0388c9300aa142c2888d7713da26841ea8c6f10c2218c6a88bab1aa6294486f80bb130106860d080df230a52fc206c0710b621a4c302860307c20f74551826784fe07e20d0ca1f01be01c402a89a10c7a40e464989fb0342123c8d4850b136e01045cb89cb04ce1cfc68a884b08f21e843ac840d11d63eb474d83c7079602d419c83171afe3dda0d0c0df207227ec31e8a1f00e2425c030403787c648e494780370e460684020412d80e2315402a40df894a01c4293806100e2015429389fb091e324c2c38637136e12944e58a1f052e18ac50c81e10c6228442cf860f122a19ec34086830e6217cc1e987b110021ff43e28bab046622a40e181c50eba1d7c15a87410ee602d406f82a3025a1dc23d8c62b1432287c3078631142218dc4db84a5139601c42938c9313f60154247867b0d061a040848587052e07845fe87730eba238401d80b5019a31fc4f68c090f851cc643f8881101a1f243ac88a917fa036a33dc2970b3e32a443f8881194220343e48759112622a48e48bfd0d661d741a1847b0ee5149e2c38637136e287c14b84a5139618ac50c86311422167c307807100aa141433d817f182a059c4f6867d091232a443b88af10f216fc0e18ae70a4d05fe4e581e100364c547814167951e059c2538cbb02fd19ee28285870c6e26dc25289cb143e0a5c3158a1903c218c4508859f0c1e18f431f867d0cf6)) (q (ReplayFast.packedGroup 6 0x271c4788735139a4ecc4e2825b073e19fc4e08c0309121bbc70b94bf11ae235446c88dd134a1f946a88ca1186620cc6a98759052e3e546c484b7114a147428c8c9f0d66197c04b8451071e387c48e4037931e06ac03889c1000a26f44e189c7243623343ad85091cd200dc71185948a13270c00289bd131e27141cf84dd2352269226ec071138200144de89c72436233c3ac88cb1aa623243f2865b11e23a6c322847d0db111763678a22889f1e942c7440d85ce37b46df850701a643144fc43ff83d20d0c1614377916e1d644558a57068a19041be417986f605e41c141e391562b741a38b41175e22cc549861b27b60ddc79a81e3104a1afc151879128b6137407343778c360784a2586cc84c320dc4f0422f8a620ad2106c9e7000a286439a8bc0840f1a6c2c241d3894e3eba0dbc8b50eb622ac56e8fb2833722ac52b8add115a015c0ec8112831b184c8ba90ab21cd059e27f8f0e829315c44af877282230d1c4de41018b66030447040eb852a2e8206dcfd12191031604a82c480c7431c86640058dee1034038805509121bac0758063018a001450a890d138e00544ce8505168a06340d58cb3141a167c27883170dfa3b4467388c9068a0d0c2ac8586810b02f43a38788800b0314659840d00e2015424486eb000a1bf44648d51119e1d643e280c50a0a02145a2806301d612cc05a80db117a282c4e19311135e0bac30c81e10afe0ad206dc4890dd61bf44648d510222232c6a980db0b221bac37e88cb1aa612244648d510222036c32d88cf0eb21bdc1c187b90d52040456a4111803a006425b40db8cb623dc6ca819a800b02142aa80c50a0a2d14206807100aa15742ac806301d6122418b831d064a0c8c00d91cb01b6001490d865b11ee232446588cf0fca35446a987591266196c72287f712d21dcc35a86b10b2209d41c04005881a03ac06280850aaa0c7400d83172396036c482800481b714145a294a902fa18c4020803107be00347e08cf8800b03142828317081a01c402a8489000a036c25984b1016a0eb415982eb22922664318822e81b7001418e801b06460c9420680c50a0a2d140388055010a15742ac806301d61bac41a883b107e2b9c6a88aa914ae2c7c3ac885f11921be47d587f70ee6036c1bb81492952263c4cd898d0222186448c41499332282c4e181671a8226ba06dc59b0d561a8c06d82eb1ef2282c4e189af06862b3206dd183131d00161918325081a0314042807100aa157407581ab000a20fc573875910be166c44191831966270a002c0c50a0a2d1420680eb021201040d58323064a0c740388055010a15742ac8489096612c405b83ad000a2154419875910be166c23c88831d8e460c31889c2800b1bac2448005119a1d6c2cd847d0e9a19ec65b40058dd612247d5874d0fee074c3d48be9000a10447ea4085881a01c402a86eb0912021463781ab10c2217c6738d51161e20cc19283230f3a12c490d8756810b021403180c501d61034038805511d2263c4cd810119662662048c0db0075021604280c500c603ac206807100aa14245da81492436196c46488cb0fca354c5d9809102ce32fc0cdc9a5020226c20b3c2eb0a1219f40b34149a95203145da860f05d632542848085081a018c075807100aa02440a483171b460ac49ea830d06261c9c7028b111c2905264e18a0b135e0784988890505e21bac24486fd1192232c46188cf02ce35443e28d5310121d6433e820d0a3a1ac48cd803b1c3e24fa080c59f036d03463a28e52810b1034038805501a2164c1d4847d02021bac24488c3101214644648d5109620e2404286eb0f16187a080cb2100350346375848910c2217c6a88b0f106612c437c94830a320eb432c840f177d031603f80d1003604040628c2f19ca2c82062c1010dee103403880550dd603ac031807f01a2066c00d8489018a052412b82610bd60a7c756899a82930ba437b840d00e20154075807f01a2066c2db8965062e1b92062c1010dee1034038805501d6018c068819b0036081c31880c50b5a206c22e41018dee103403880550dd603ac031807f01a2066c24482eb0a223de40489483020223244668d5117561d6c0a442078dd60984103899b0bd6282a130c9c30bd6263a103c29f1d5a26644d78b3b17cd066e00a820682934314259859501a602d40ce811e81a30ffc206807f00e2015424484ad01a21e840cd8149096612c405a83ad056643d415b914900ba08d4130865308c6445c36d8dfe829301fc075840d00e2015441a8ae71aa22ea442f88c90c7e486c36e40d1895a103403883ff0dee018c03f854b00aa52a431880c50b5a2de46f2819b0bce193c02f8149100e02ac09d807b01a10ffe206806300fe01c402a869b0d3200341b283ff295218c406285ad16f2066c2ed830f073a05021ffc40d0d361a640068365095a01c4075807f00aa1e840cd8de3061a021c1ff419b85e21bac244831722a61bf421488c9118623346a88bab10121d6c25984b10a3214746178ebd1e260e242274087810e522c0cd810312411e86288801505d6024447080b501820e1437b840d05e2018c03f807100aa1bac24484b3106a2b9c6a88ba91012217c4648c8b0a32147412c8fab1e1a113a3b8c593185e11e46208f64836f1bac244921b0cb6184427488c911963a2466c81b71942354c13582a30766) (ReplayFast.packedGroup 6 0x331c05a80cd0406265c0e581ab022a1ed43b1803c83730cb402a8a05140628dc45b875911662a4c6a989010cb2197c5398b9114022fdc04483eb046a08c41468973039e113453189ac813f01545028a03146e22ac52b85b714f6240424c8659013e274c5398b9114022fdc11a9237051a0ce40e78a7f1359027e51b88ad109222dc3ac88b50eb622ac52b87e916ae0cec53e83a5013e12442e2838b037218ec1c041b98cba197c0d48b03148a0c0c0dc873c892328dc4558a57074a027c0698a7d067622dc3ac88b50eb622b43f484ad038606cc3bd83850e7a136452284910352460a3bdc073056e3b5c05944d9800e1dea248c09f092225f407184d90e822914423847b27ad126602a8a05140628dc4568849116a1d6c4558a571166354c5ab85b714f612b44809063235a17040e1838b0932274c19d83a50cf2027c39e8007101e1dec26c87b7a9920eda24cc055140a280c51b88b516a622cc5498d53095a3b2c05a80cd132e06ac06c9451021e27c404f8d4f093240bc42386af1401138e2f484e28f0b43bc0174753879e50f234fcba914ae2a0416486bf0d820a841518ac703d2338c49a467b8b6a1934236846b15420c4a26dc055140a280c3658a330cf629ea1bfc055140a2ce44f842cb8d3e136c165837f0f091a7e34f82dd132e06ac1658555190e17aa34fc1f509b6015450282cb06fe27c42aa82d301a631b44f184a10d8e317c58644db89b60b2e3db81f5135a075c3a989d300aa28145018623052e17ac45988b70d3e2c7c3ac873304120ce416581c318223a2a3dbca030ea6274c2f5869f0e660b043d8c3e121f51a7e45b87591166354c02a8a05120219f434e869f05820034938857b135a265c7fb8b5114923a6a06cc19f01b2043a3d0c183030e3b0a35ac6b511911e7607e84fc843f0cb416d821e8eaf16844ba4643a0224aaa063c4a10c86031a3a9c693249d0d6e250864306b51a363a7868c8e8f26b479a8a008e530154502890b1ae11c7e9f290be8dff0a2437ac19908ea0032372ce87212a03543b2428f846e08d4147800d082e108444c46db80aa281430d862114022fcc4ff46d987be11da35acb4b0bd51ace2428a6512fd1aae2cf868914a91a462868729024108be0e8822f0ea519ee5f98a008c7f038449a4375868a211a034c6ab0d6e0154502861d0cb6280436688b31aa601a435883750cf60a448cd86911156295c4568b570dee170c35586b318a10dd602a8a050d9a22ac52b88ad16ae1bdc8df82a10cf2415c19c938f141101a602a8a050c3a1b344558a571166354c4568b0f16ae196c31f84550d6a01a433c8375213101a602a8a050c3a1b344598d530cb618fc22a86b5052a1a1450480690d2228044558a57115a2d5c37b867b0d561adc2e186b383961ebc3db81ed05860ce49c746ab80aa290c502469180aa281430e86cd1166354c32d8cbf1b2a115431f467b80aa281435d8a428c7f0154502861d0d9a22b4587865b1a3218fa33cd1bf05420b0a31fc61d0d9a22dc3ac88ab14ae22cc6a988ad16ae196c52186bb20c61a4451e888d0c820d143df838105860a5c8df81ec8c6f418c37f8a3c8c3f0b9c31a8ea081ef240475e80f68bef06ac4cb45f18b4e1d122f5c0551ca9178e02a8a0515ea015450286cf115a2b9c2f58a090bc634644ff84351a5a12c22f5c055140a1b3c4568ae70e2617ac35c84850df219945bc854e8bd71c4c7228cb30a9d178e3328a0900aa46f4502458799121554932456d876616ec00587808a9f27fc0388a128a13038c162818718d913ee7cc86f489bb1b3c45586e9166e3fec43d44cd87c6129c27e44cb8c4e16ac349841f0c060d9438f439f8caa19447ba846f18b1031e25084cb099a0f1c063805e86b712845ff42f380d60d6a096c50d09fe01c44df898f138234dc01b906c822f1b2c92b88ac81ef220c2cc40978b62297a01bc117139a03dc4e582f3006e271409689a51386185404b84dd131d03de08b89cd111e03da08bc4fb1396271c389811718060e7a08bc4fb139603dc285941b078e045a27dc2f3006e4d7c4e242f3812e04b401b80f7008218c42858409093617dc36340f781ee26f40028c71139503de4de80051396271c01b825b138212244e289c301ee26fc7118ab9139a1cd417980a70bc503de4e18505006e27142cf812d134a26f400289cb138e186404b898f04b6270424488f10356029c4dd8c7b0de6273417987350aaa15742ac90c10e5630fc19c82891ca23eb427d880107a2354465084b1096617c41d980b70f2d00de04b9039025a142401b89cb0e6a03da179c9c1025a269404b898f18de217c43480a710661d644dd851d1f5a0bcc74d439f814e273409689a5012e0e7c4c74509806e272c4e689c71c4604b44d28097131e029c1cfc9bb0de217349608e0e806f04b404b8041000a26f401b86250b56153a01bc005137a1bdc04b803711e504b604b898f025a14244e5839f137e388c18480a70e6a26ec4e68f05203914262848005137a1bdc04b948d006e1cda284c005137a3574096439f825a025c81c412da35226f412d89c1000a18dc04b898f0356272c5728c3b014e141439a8c7b1c4619e204bc39f025a1b5c04b80cd146a15b44e089c32766271456c89c7056a272c0e184e8825b04b404b439f9a5e025e1758ba72952270c4de80051396))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32619682b7019614c458c8e2b0bc1024602a8a050d9e22dc3ac829717fa188c4598b1f0386082403b81dd03c228046c689f10abe024205dc1e1147901de311820e809f0154502803d13fe0cb42e889e313821b3c45b875914060bc437b8901021206ac03b804f048a0e0419c830f29163b2c62582b280ef06ac0848055140a1b3c45b875906fa3a6c19c89ad061e074499f404f8d9e22dc3ac81ab230622d43ad8b53115a2b9c2cd847b08fa1fd40ae84b919aa03641c5909d108d00f601e8055140a013c4cb86cf116e1d6445a875b115a2c3c0d58901140e435c17b8a430df20b1c028882f0a5d00f601e89e300aa281402789970d9e22dc3ac88b50eb62d4c4598a93035628244808077062e0cb4804838306fa274c214826d06720cfc19d89c105962804309859f14063a6c14a89ad05b60b4c16880d303ae043c2f980f7017624c203bc5b700aa281453d86f7007a0154502804f132e1b3c45b8759116a1d6c4568ae7035628244808077058e29345018b650b36155423c86ad07060e04524833913a61fd45b9830f011208dc0ae8529001a0a3c36c85ce80ef00f44f18055140a013c4cb86cf116a2d4c4598d530356280c03b81c3056e02d408780d3193612144bf848716ca155460e81851dea15dc500885b16be1d3a03bca0300aa281402789970d9e22ac52b88b31aa622b450490e7186e280435e86bf01920b2c4e08077135a18bc20f813501120cec4e940779892365422a8636809f0154502803d009e039c03b86cb1a0222b445988b7140e354c3ac817513a60cb41bb82e7135a280c480829718923654745838302f209d419c81a916e6220c11581c9049d0dde02a8a0513c61b2c4568ae705660ac405a81c3186e1af425942bf85ba0d847218b7716220b4a0bac055140a00f44f1804f01ce01dc36588ad16ae1fa44558a57116e1d640ba89c114120b2c50090e703863fd405a8ae719aa28241658a010b3e0b7401e89e300aa281403b86cb11662a4c4568e5f109227c415f908082eb0a7c19d83a506fa0dec17f82fd0cf206a404d823d02e901de02a80771409039e01e89e300aa281407386130c4216f450089ad01de2bdc4f840e7858e0154502803d13c61b2c4568f9701cd0b1e32e8a0281cf282401e89e3009e015450286cb115a22d43ad88b70eb2114c4bf84910916121c24686c11156295c3f4810912020b1c1be917503462c0c3b582ff0f22274c07382c513820d8441b42c79156295c0848901067220dc4e0837709321dac3c8874501ce0b1c0f381d9140203bc4d6449183520e0c2cd86ad1405114e01e8055140a278c36588b70eb222d43ad88ab175222cc54988ad15ce013c504890110920f6c4e0891b054212441a1849908a606a475e8d450b360ecc3a089408933197c501449186fa45d40d48453931635121edc055140a391448082cb05ba28041ed89f103fe20dc0eb833905824aac1be837b22ea11340d181a904de21ea1edc2cb140201545028e4512022af41ed845306720b4c16880d303ae3b0c13d92aa88a70dec8ba906f0fee1dcc75a826f25550f6e0d187a106f90afe242897f03fe03d40eb81f1251a28ec27e41db9522177c1d98962809f00f44f18055140a1b3c4568ae7051a281c18b810914120afc0ed804f085239141da848d097202f43c387f3064e278c02a8a050d9e22b457384b9016a25fc2428b5707b650f434792f71dc2070c4d68f1b14010afe45a875b115a2b9c18b89e30636057475e89d30966173c2aa84852396141c2e984f307be00320edc03d13c6015450286cf1156295c456828d062e04245048901057e0ecc22987f50ed61fdc3c38ab703b612bc05e85df012a258c1d2859f13820b2c50041db93c6015450286cf11662a4c4568ae70b6e24042598c390b9e121449683db018250f497b8ee1135a28048a081da87b7141c2428055140a1b3c4558a570d660f6c4e084f901a60e92229c03d13c6015450286cf115a2b9c1468a07062e0c64124824d08a602d425986bd235a280a229c9d3047616dc76592f703a90afe5738b57096212e435e848d017a1e243a68249049a171a146c055140a290c501403d80aa28142db84a1007a0a344d68fd7115a2d5c15f80cd08a60c5c0dc82b71402070c0ea8f1b180e307a229c055140a128401e8a07051a26b43108b14857f015450284a1007a281c14689ad0c42265c58a84a1007a281c02a8a05051a26b44808325037228047eb88b70eb206ac17b88b50eb6290c70e93f30b3601442298cec851b128401e8a0700aa281448081b91402184c07f88ad116a2c3c3ad8a430df21bf480d8665062e0c94028882f043e265c0d5852e843f033497b41b9894229ca01ec7db00aa28142db8a0914f6280c51b88ad116a22dc5ab8b530eb61d6401e89c1013e274c10f82db051a265c0d582bf05624bfc18b81b9218e0df215fc055140a16dc53d81c3039e17145fb83ad129e3c52146c6e7019a070c0e785c517ee307a10fc055140a24044d6821f132e0334118c2dd11c1087e0d58b511d3629242cd409f865a3fb45bb809f27aa3b2c044912e813f087c3e3403d80aa28145048a03146e22d45a9809f05420a7c4e9803d06720afc0dc8ecb14b2070c5fb84bb235906e605a80cd185900f619682bb00aa28145018a37116e1d6445a8b53037246b40e190ab1d96) (ReplayFast.packedGroup 6 0x6a41ff8882809f29cc253804f00aa00f437b8c51059627042d885e5124e426c501873b00d234c404b89ff0c522b12027c055007a1bdc628892706ca4e3a026c59309be1144536403d80aa281457e80ff132e06ac02a8a05007a240456e804d0692013c50386cf115a22d445b8b0f0eb61d6417b808d82321652027cadd009a0ce407f804f13a62cc407c808d0672013c4e98b3116e60cb401e8c8501fe1c4c02a814b05b20b6c13f81fb02b6522c817828682b73b2c0bf93d481f3013419c804f13a62cc45b9832d007a321407f814b05b603e40ad8eca81f30cb4a45912f1bc603e20adccb327a903e6a45912f094203e20a5c2b305a6522c0c7912e809b00f46ea80ff132e013c38d87191682052c0268a06829706ac02a8a05007a24043678b13171622d445b83230eb61d641c0826f023325442fc8d18809b06ac02a8a050dee1b3c45a88b70eb61d641c0837d02b609143f78829064e01342cd86a908fd03fe02789d3007a1c4c02a8a050212052c4e08c8501fe0cb40b384a10ba2087c66389ff27aa26b47eb8b7318860464455821d255a2b746128dd5175e078c7178a010a06222c27b416780aa281401e89e30d9e22ac45b8add14ae1d646ea8bb10e322d040b38c9b018b07643c18099017a05748ea4099813203120ecc78d0ee63e1413982c882cf1b040b34185993633540b3c48d112d03fe02a8a050296270401e8c851202281c1bf80ff13c61b3c8de8b8b0bc622ac9f181850dfa2b74191820f175d03fe02a8a05007a052c642837f1382042402789d309424a647d0844522a6087c4d686db01fe1ca42b381e314e628020a5c055140a076450382dd009e274c0a592a9085216dc0b389ad007a240492391bd0d9e27c445688ab116e20dc5878add0eb20ce486b82930e36083e4a88fdb0cd1076602789d30296015401e871302ff1ce462d414b82ce0b7402789d3007a1c4c0bf832d1eba052a0bfc18513fd059e0bf81d113fe059c0c2c28d140d059e0bf81d113fe0b7402789d3065a0acc7ae80b502ce22b457381d30b9d059e02a8167140905fe16e86b50562013c4e98317065a1bf450341678d9630a430782ed140103d68048e4317dd013e02a8a05009e281c01e834105e21c4c480816713c61b3c45688ab116a22dc0db8ae70fd22b7452b875b0eb2351c7098b750cfa38bc07a817f132e044c4e082dd03fe06140d4819b00b60174214852103b20dec18b82b30a62477a0ecc34112920de43d28743047a3cda0cdc2dd2012390c5e6418586fa0e042cd831706320c6c0ad82b30fee02d421884b882ff0d0448081ab186a0e042cd8319063609bc4418a0281eb0154502803d02ce1b3c4558add1c26351c45b8759116a1d6c0db88ad13c60d0448089ff01ea06ac61a83810b360c6418d826f02b6220c3fb87d5076a17e414c86210bfd03d64ff803d0e26015450286cf11562b747098e2f0aaa0d045ba8d4714ae06dc45689970226270407a817f05ba061450088e1094e2c5c060418585ba1c4c71785e5210105fe0ff81d701ea01545028b6d094e28045cc8ad682272d0414f81130002225a0b3c04f140e0154502803d06821c4c25686cf115606dc56e8e1316ea38bc0b389ff02fe265c2b19297033626b20bfc71300aa28144558add1c2638bc2aa8d47116e1d641a08901035630d41c083190636056c3fb93f31e85059e1998166809f01549168a04807b013c50385eb115a2c3c590804f141200f402a8a0513a60d840bf8587132d05fe01e8a09009e281c2f588ad161e320c15f403d807a12840bf86c6807b05fc4e0804f140e0154502803d13fe24044f186cf115a22ac5738b0f14ae2ea486b86fd0df20c5c1918185016a0acc15b81d105de042469584b1086a1fdc3b58787017a0264049809502fa24e487589f0830b01545028d2b193505fe01e85ad13fd026e2d5853101da0b740bf404f807a27fc2d6803d13fe013c4e9810f201219dc2148317141224040c28997035617ac45b809b0eb227041be86c70672128450180f7135a07447fc82db034e343a0c2ca09007a27fc02789d3021e05d48048429062e0154502890102f22704367809b853e0cec45688ab116e1fa452b8759074a0bf417f837d06f608f404d8b0282f30b2c16e86c7015e03040bf4175a01219dc18b8055140a16bc1e185e10bb6070c0e882a90c1e26b436688b3116e2c7c3ac8a03052e40f474582091ace2702087ca0914060154502810f132e305c4d686230da601545028a091406043c4cb8c17135a188c14b8901115a22cc45588b715ce354c52b8ba90eb205d44f8817913820cec5fe8a7d074a4e1c81e907303ba07640708a010632220c2d58ff70d8e12142508f091162278a0bcc055140a3d7416e89e3056602d441e41759156295c504810f132e305c4d68d8d14024e1c4e08135906e0b0407a85831c29043e50180f7135a074413440f780aa281431186d3116e1d6445a875b1166354c0d58055140a24045a88e9b067229242cc827b1fed013e01e89ff14120154502832d0ba2280c02782cb06c22ddc15f8a012916185c51990fd1d9622cc4d681c3163e410c064c1d705b211cc0be9376809f282401e89ff140601541968a0513821b3c45988ab163e2ea40278997182e26b414b86230192070c048820903ae07845008c5f1b1a1214073cfd30789)) (q (ReplayFast.packedGroup 6 0x5fc2a8841723ea194a0e0c50b105505fe06480f90616253c2508147015204ec0c88129050e0c1c0bf865323ea47e402f417f884e442421d84d082cf0d941b18122820b12840ba81050a1e323c0b341758a023cc207cc4a1129e03243638b7900e602cc0ca80f9025205d411a830521e905d6189865323ea454a094c529214903e6326831322a610ec21c84d08193032407c8071093a04e4056894f10b233a45bc853f2406051c03082350e6e400463e86e9062639cc19c800d062e383458e8e9112f103e601e817f00c204a41b0817505c60b4c06980c9129e04f49bb80ed00fe2ddc18b86eb0dfa232407c88cc82ff04a406481798e6a29a20bac0c9094229cca6341678942143c86841298252029c030415b91ee28345058619135d04f64a7934e82531bdc5f880c8821f0c1c05940ff91ae236c07ccbab0eb6431461740f7919223345d5875b219a30ba064c0f701fe03e406482df1776008c8888a4717f103de07b80a705be18ac6c140ff85ca234c17280f7014e01844ab80f9000a2784064803d0046034c030800513ce02b437586a113d103e6053917701ef029c030800512ae03241b080f9119e1d6407b84d504c20f049b940f792ae029c03080f906c203242c080f71a1103e601e86eb07821bf207bc0a700c201fc002895712fe00f437580c91186233c40487590a3a049c5bb9185062e4dca04fc09f185d01962d8869300c9039e377886110ba2eac56e8dd30e2e03561e88dac8193029c0308005019227944f4865b12ae00f437582e30df223245d58ca101aa1cdc4338aee81ab018400280c913ca0d8489e89e70b3e1844171836105a6034c89e89e70986075c9e48957007a17bc33e924f0b0a43144f040c980c200144ab803d0dd60b8c364845b0dfa23245d580c900aa0d8461082d309da2782064c7130e6e367204fd10d11ae236c6a88bab0eb6311c1d687708123006c4ed4069827a013a02ac0ad144901369d786550ca22f74237835c807b0134503803d0d72015450280f9013e03544d686cf116622ac58f8ba914060a5c0348623138203fc0648ecb0566070c17782090212075c0f08a0101ee317c04884a701cd03de03489c101aa26b4501829700aa281431186cf11662c7c0268a0701f2032476581c304120784500809f007a1adc4ff93d5186e16c43498d7a8193027c06a89ad00d22704501829700aa281436788b70eb222ac52b80f913a629f41d2833b01ee4e1c0eb80d30702265c500819d0b621a4c87d89230c0a0fe408e406981aa26b4501829700aa281436788b3163e027c38980f9009a281c1658a010c3601a44ff80c913a6043c07b81750b5a05e44cb40c9865a3b2c15f836116ee070c064820880d301a44cb85b700aa281406a89ad0d9e22dc3ac809f01f2013450380f71d36274c18b8ecb27aa3fb2034c055140a03544d6809f0596280430d806913c61b3c45b875911562ea44598a93115a2b9c07c803d0d721adc16e8ff50566070c18b83db21cd035604f80f900aa281403489e3009a281c01e86bb0d6e240406a82cb25fe0b6c87e8a0103860acc4ff8613065a30a456983b513a622b445988b707662d5c5498a0320e2056c19c82f9067e0b4c16880d303ae2d8c0e081290ef1056e02a8a05013e03541658a0100d2278c07c90fd13fe30a445b875911562ea44598a93115a2b9c16d82b3062e184c97f81c321ce00f435c86b707b617dc1be40d580aa281403489e3007a1ae44e086cf115a2b9c0ad80d50961056e04f804d140e0ce419d8343068a2dcc4e9832d13a61c4c0268a07007a022411b880b12e6113442340d580aa28144e086cf116e1d644558a5701f200f435d82c501a6035418b837d033a06ac4cb82e71b7d035603489e3013e1c4c0268a071382056c4e9810f13fe00f450186bb00aa281436788ab14ae0b1416188b70eb222b45ab80f90d6e240415b821b25ee070c4cb8caf20e206ac06a929b06fa280418d81e71315056e02a8a0500d2278c36788b70eb222b457380f9009a281c01e86b912020bc476592f703a2265c4ff81ab1c8a0df41c082450fea057464d409f80aa0134503809f0079052e35c916c81f302d407c40ff80aa281436788b70eb201345038317065a274c81e8a0281f30154502806913c6304c01e406991420134503803d00aa01a404fc739004901a60268a0700d22fdc19984a1007a1aec02a8a0501f2274c7658a59013e29cc0e783390e8e270207cc04d140e280c034854720122fdc07c89f109b622ac52b80ff132e03dc61189ad2566270207fc4a101fe0eb428684ce82333b6c51e40ff809a281c034854720120154502803d066629ec4ff86b701fd03e602a8a05009a281c034833314f6151c80489ff007a1adc07c89971f420eb407fcc7515a503e60268a07140601a42a3900917ee03dc7ef89ac80d32284250804d140e13441d6804f169a27fc01e86b700aa281432c84db14f62a12027c4d115960f342ec92dc809b013c500803d124e1bdc62886b90d6e0154502890100d219f42948a030e760d9430b8a330e5e22b445988ab116a22dc2aa82071bc62c3c6a98a9317521d6c3ac89f1062e1c048cd8bc3009901a60278a01007a1bdc62889270d760154502890114061cec519906b0e5a1cac45588b5116e27c419c83610aaa295c3ad87591b6616542c990231382) (ReplayFast.packedGroup 6 0x674288811e8107011400d80ad0de20bac0328c9517121cdc01b85cd002a2b6414f825b007a156c70788d50fd220cc0408a53010e122428c822d081e16740418654810f35b44f3408384564f5460882fc8103032c81a40658f1e020402286c902f2019404189ab13ee011400d87130682021c16f93b3132a05d47d68e2f0285021e0328083135634344fb8045003600dc1a087131f5a20043fe87df15ba1d9c52785b103ae19f464c408380ca02044fb80450036222447e82e9061218b439a80ad235227849d98607132a00dc1b681ab0bf6155471885650ace16c4a58841f13e601ec0419183186a037c423831708fa0ed432e859b16ce021c43080b705721f94494902a810700dc0568045003620043fe87df15ba1d9c0418b2903ae19f41ee80f681bf06ac8c18bd7186903560308005008a006c98c892e813f01840028045003602b439b8eaf1b8d02069d99039276601840028065008a006c4f0899511be39a416f8737006e01c4203803c80cb011400d84d5037201940308005063a2c8446488cf0fbe1d649d9808126e62114a3e4065808a048c26a81b902ce25fc01e8871008a006c03289e90c0200dc36e82df10c2354461c80b50c562384846860680cb13540dc93b302ce25fc01e8871008a006c31580651326318c01b82df278e1cd405686071a3a26a2032c1b90c56041426a93b3008a006c0b3803d0de625fc43885e50d92027c032914900820fdc36f8dad0e6a02b430380df219a227c01b8b2f01c223541168c9d106610b204fc167007a13540dc93b312fe21c402286c91332095c63793c701ce03e2032c167007a18ac26a81b9276625fc364809f00ca015204fc62b10e2135406f80e7013e035426f41058dc640cc082417994ea01520b3d3b3037201c408280ad10e21354022801b02ea261c0b388d717563a0a0bac4f514e502060dc907b0101059e46d875b11aa1fa446b8bab0fbe354426a81b900e202b428a8871008a006c01b947d000a2c942438ec320fe449c75e8061045a03843ab8999024718942964105815a21c426a804500361b2417482eb05be00dc2e68987053e097c46b88db11ba2cbc6da80dd01c635443ef8bab0eb61d642438f65151a2634837822d224e3cac81e839306320fc207cc73500a9032653991d0804723842328022818f011400d8037053e448c7438ec1262502a628586310811029e4c6873f135501160538061000a02a408280c7019201144f340c981920c5c05480a700c2001406389e912ae00f465989e509d2070c15892cb05d613c2064c0a700c2001405480c9018e048c65989e513ce00dc4ab803d0dd61bf44658d5313d22324650865b0d5e1f946c484e90c220fac47c80f905420a8c0b38345057a20945bf83870015059e37e88cf0eb23b4485581a303520ec44234123820a011406340f98152255c01e80a700c21bac00286fd1196354c4648ca10fbe031c4f484d511f2032401b83ff196603e44f2859f0cb618443d686af092a125c4128765280d03e632083451da1031e05480a700c200144ab897f00fe032401b89e118ee264c17580c701823de4a5f88e0818f02a44ab897f007a029c030807f0dd6001406383170dfa230c4048519081e232c6a988c90f8a454c064803713c231dc4c982eb020a152c2da86c707460e74091800500fe00dc4f08c77132603e40a7864f089619f423c94bf002a23dc7e540f9888627a49d98511297e279c20289a9275a23dc07c40c78152029c030800512ae25fc03f80c9006e278463b899305d6041401e86eb1b460acc15880c10b6a1b1c1d183a702ea230c404851d024e0c4c187823502ce031c02f84370c9e19bc23b84bf0e4e30020bac0a700c200140548957007a27a490d81239ef22792082c0a700c2001405488f912ae00f437580c9006e0bc40568f9b236a2ebc46b88d517562c3c41986fd062e0c8c192810512fe278428e85190f26049c2178993061e369c3fb82eb06e61e8c5f482b302e60304099838501c2104422b84e6820b029c03080050152255c01e86eb019200dc0568f9b175e23545878061000a1cdc4f4921b1612279207cc03918fd03de64c83ec818f1a640b340a9894203dc063867d01f204144a786c70276051c0a086490a520c340548317015a38bc091854719f60182091d2210aa102a64a7810501523ada082c0c701f2331207bc0c701f2126c08280f70276331207bc49b0a0203da082c49b018e03e4082805f02ea33144a780a8820b03e411a810502fe221a082c0f91bba0cbc11a805d03c6154207bc3bd1255031e0bc823501ee142c06340f781f2070418783170942253c0bc820f007a08dc11a816f17ee017c03086eb020a048c45080b302ea034c7d48a7900fe1ccc05680f70df9086e24792fd09c1041607c8179046a0704187816f00be253c064807b00e6128408280b2838305e4250894f046a04ec054805f0382111423341c1850e253c05481c0841f08dc11a8139248a480c006846d17062d720bcc0f902f2078e4a78147062905e607c817902ff253c054831482f305fc0bc81d9889210ec329417981f205fc887817882ff128475b417989421b1c07c805f246e15440e040f9819203e41858191129e051c0548287027604a40e0817f02f2294c2a3821d048105fe07c830b129e02a414380c9032204a40e0813b028e))) (q (q (ReplayFast.packedGroup 6 0x3c02285ad0c9e0a04328823718a2027c1b2800d08d60ce401e86eb010e493c4e58a230d76176c94f8a191e6a18d44db409f801e31443998087801e314414080450b5a194411b85850c9e0196236858906ca01fa022c005001e314401e86eb008a11643848281013e0194043409f800a288c31189b7099601fa043c00f007a1bac4fd8c510502011422c80872136001401e86eb14461b344558ba9066a4a7a022c00f05023144022808786c201fa022c00f007a1bac32c89cb008a314403fc00525f10186002938e808b0014007803d0dd6288c9df870914220a04628890b0d761adc19c836306ca003422686cd235a011445988ab0366354c52b9063058a01fc4fd80e300c201ac51e87bd204207b203fc00505023144032c73b20d5018600286bb14461b344558a57058a1adc8d688b70eb242ac4598d5320c6011407187730f5e40a2022c6bb14b5003e0388301008a051c002807102c6001428a80710602011403f8061095210942da81450d6e1ba45118087151233bc32c8709277e019445688b316ae2a4c2e083ad0756386c1e8800f114a08dc9fb8a1880cb00140388301008a01fc51193bf0d95018650886e90a9d01160028071008a029c030404580e20c04022809f061e0c4c11a88e5151602b40548064815b23940cc81950a76503c05940a9800a01c4053409f800a01c404f80a78dd2058a04fc00500e2288c02283010d72454c20e91c116ba27b4472853b00ca326c0cb8ffc808b01c41808045083a192c95c4045895600140388301013e19f435c855508ea23945ae92030dfe0c541878237062e36944358a79016602d402286e9193627ba04fc23520020c4c14482630caa1b1437a853a80c3109425480610a71021e038830100c2051a032c06100e20c040a3800500c21ae451188e500ca108c58e853b13f6155464489a1010e02cc0698c6a810f030c022406580e20c0400682371b4e07648a9406180e20c04030807f0a4a0194002807114464efc36588ab175227ec25486b92592137c1e882cd11810186002806513f612a421285b500e20c045118afb0aaa018409c819913da0c3c72d83ab07a2182a030cafb0b6a36f447380610b11019621285b500e20c040328afb0afa369411b8c7d0506195c0298129062101960388301027e019403fc145027e12a421285b5170e4dc4141805f082a0032032c005143e01c421285b50602289c35b8a2314224efc36588ad11662d5c549806511820eb422285c100be196499d406587a20fa44528a1880c32bec2da90bb03fa3062022c00513da052c51140379f42111410f84bd252e454c8f44031893602cc0a381410b1a1e62011c00502c5006ea57859f043621243e8828b01c621e441883b507d62f5428c401580e200f2002c065008a006c00a802304b600f43798005006e0a7c06a8b6b0062279c4c989e926322a5c81f89e10a0a2d144d4933528d900c6032802304b600f400a800501aa2dac03f8c0104b603540ad803d00fe1224022801b006e0a7c3798087042a027c2aa85590aba43043958c3f0672414405380311002224c05680a900c102b64cc825d131902a642b81ab11da26bc1be9183193e2f5a053c55519f2062a04fc0450036027c4d88a1513364e4c0b28c6e813f1224022801b006e0a7c379803110a2218428c851d0b26165436e83a9085604bc77e859f0efe0a2c54983b307d62f52043c045003600dc14f803d0de602b42e6855b0e363a3c01888d680ff1224022801b006e0a7c3798735015a17342ad822d03421c6c56088d711b635443ef875b09662ac425887671d0e19041d4809902160e343b2899a80c32b04a5189b280631f7c3d6859f25e9001616f804500360194011825b007a1bcc00a8005006225fc5b5844122b61cd40568e2f17da235c46d8d510eb603fc0698af11646075c0f88c3d184e0dc40c880610d8e4c6c05a8c2f0966279c4f48ca313c901863629121039e14841cf8673100e195a018c0150046019416f8d9b1c0e100a002c04500360184002831d1642233c3ac80311b364dca018c005008a006c59088cd0eb6264c0d5807f0b29008e00a80652352010401880a9010e0b7c011408780ca00548d48041006202a40438015235200c4032804500362a7c39a80ad0b9a1bc406392de810f011400d80610dda021c038803d1dfe00dc022801b0fbe2eac4399387014d021e03f804500361bb404340318936027c018809f2352032204fc50b0c623ffa018c50b09360d6c00a91a9129e01cc26788e10062037c6038fb900e2043404f40df808a479c87a4031808a006c01b829f002a46a4020850b00ca2a7c29f87350dae00f442980ad0062156c74783d117da2f1446b89b3135e32844524087815a01142e68086818f32940634087a422031a040c6c30a5100561758081002a3c6439a80cd0a1e0bac82a8125008a100480982b523d2134a00ac08100e200f41758065008a3de4a5f801517821cd41068061000a279432d84e90732070c2fa91d0810706a45ca4081a95252fc05682eb00ca011404180870a2e38bc06f808123a2294c362939481bf011400d8fb100c1021e0418045003602b4378808700c201fc7998e0e810f01142e6803700ca020c00d80ad0de20bac56c801525be096c46b88db007a25fc7178d510eb608b40438a670fae30e42ca80d3016a) (ReplayFast.packedGroup 6 0x90a132c2dd2101098e3be8a6e84c31bbc2b840e98b6203a212fc01d1315097602e91248193160c06440f585ba03d212dc5b507c9095e317908c849f0b6c13c424589363f1a120c5b1199508f616d91f283e716c40f9422f85ce08ba036c06d025108d633885e6845b23bc02a422b9e960502112c841024908762d58536842f4efc09b42159c420152108c8a302b508365168124804b0094007403f807e18bc106420f8a7600f2106c1f5164e08948538cdc83fb185c2f741f1801e287c3ba813683db033c7bd4005800a10320f1c00504c907660028b468383001457141a1800a1392021c0050085066600282ce832f00146e64195800a49920c8c0052975063e002940083170014a32417f800a3afa0bec005260505e600292ec82eb00141984167800a4c020b2c00505dd058e00289b482b70014488414b800a1ce20a1c0050a25050600289c88273001450e4137800a288a094c00513f1049600289ea824700144cf411f800a285a086c005141d042e0028638820b001451540ff890e1bf467388c9118606ac0d18d5117562b7459b84b309c23c4c5d786a70ed103e600e8905121223e447e8613233d03de28c851f03023e9a078c4110a3d039e19281a919cd037e71b848f013a3c343e888310a39035677e859a81930f7c28384f2818f00142cb40c3891e3a22056c849166a29fc24b873d2095029e2c287271b8900de01b9298810f003c50c89cb08262842032cb211c7d00d65478237001a129c2c2842108d650f427e40338b5e0e742f0400f800a1adc007803d18a20a043758a23006a19f4294869306ca28643848617006602b416c81d70bde2a4ca3b404586ca05f4363857b073a17840e8891309860aa42394033800a00cc007803d0dd6314401a8693050214a41b28065008a284422c8709143219f451186b71396021c187830d026e08d402f83c30bc2074455389b6810f0014007803d0dd6272c0198c51006a1a4c140852906ca01940228a1108b22864511867d122a021c253839d0bc227ec43281d1136d021e0028033001e00f43758281006a3144294836500ca011450886931432288c38486170cfa1adc8a983c308363d5c69d4033801e00f43758c51006a1a4c140852906ca01940228a1108b21a6c01980a7139632cc04340a785b20b4c0fd821704221772043c005001e00f437589fb18a200d429480930d26286451187090c2e05cc33e891515921adc2f785ed1b5607a449a4033801e0a0462880350a520d940328fa91f8200cc2ea40658d8a16d40a08cc4808b0194007828118a200d42948365096a029c18682350c960112032c00500ca003c62880350d2600f43758a1914461c2430b82810a520d9433e86b71a764994007803d0dd6314401a86931432081c4fd83d3010d02b6002800f18a200d4140852906ca065c93240a7800a003c6288035007a1bac3498a1914461c2430b85b70cfa0f448458a93116602960028a38813f0fac57f4087800a003c01e86eb13f6314401a86931432288c38486170cfa245435c86b70aaa30a46bb92ab11560f543bb8c4e80cb003c01e86eb18a200d43498a19050214a41b289cb00ca00140078c51007a1bac4e58317006a1a4c50c8a230e12185c29481730cfa2454379890b0d721adc07880fd134227ec05392ab115a22cc45588b716ae2a4c5d48759157a2f0c3b9806b05e61ef46b48e8b03d6069452291be808b003c01e86eb18a200d43498a19050214a41b2869b061e049c0c781371c52017c03289cb000a10a4007803d0dd627ec1c28c51006a1c243498a190a5205cc33e8a23122a1aec35c804507aa0eec1d5849f1956029c95588ad116622ac45b81e90eee1d945ab8d5314ae2ea427082c5014a02e4102893080cb001433e864314450116002800f007a1bac2db8c51006a1a4c50c8a230e12185c33e8ac9211500d602280350b6a193c1d386c6806b0014056809f0aaa003c01e86eb010e28440228a230502314435c90a30b0a27ec032814f0c9e28643628613185222ac5d484e1006a034c4e580b306c22ddc15582d2806b001401e86eb13f6288c35c84e118ae034c4d080b3016a030c01a4065801e3144140809f015a428c2c28064815b001404f8555001e00f4375808714220114511828118a21ae409380bf0b62286430980ad0b0a08dc329840f0d961fe428d40bf8ca20a3c32740ad813e064c2c4800f0502027c0228c5108da194c185807e8153001439d409f800a003c01e86eb010e28440228a230502314492789cb015216c43998a1906720d8c1b28613001a1b344558a57175202fc185865308d6027c05689fa817f0014007803d0dd63144140924f139602a4399833914461aec0438a110b62286430986cd1156295c16280d30b6a1b140598005016a003c01e86eb0152288c2da8073005632aa054c00f18a202a439940ad807a1bac48a86bb05860b140f381e901c618fc87140a9800a003c022864f0502194411b8c5106ca003420b84210e3e00f4375924f1396288c235844d06720a3c20780871422245435d86b90d6e027c4fd80a7115a22ac52b82c3058a2a040eb80d301c6268487d80bf143202cc1ff895903ce18fc2508397076632aa053c005007a1bac22e409f8d76129c27e80d318a5021e6598005001e00f437589fb010e0eb45118b7909422bdc6554087800a)) (q (ReplayFast.packedGroup 6 0x354c58f8ba919c631241048f0904e602ea008ca9f025a2fdc2a384a106661c0c00892b314e6010401880fd0d8e042c0f68253035e05340c884c5081505368c5846b029906be2418463029b1a643294103933a1c545b2403180d204b41998011094229cc5fb92b301f622d43ad88ab15ba22b44198a9f0e06152416f8031047606bc24786ef0ad635bc28c867d081e194c12981ec802304b41998bf700220702040c59f0de6079a008c12d153e1c0c2a481b10666151c5fb82df00d202d426380730b6a0e649d4835b073e00446a781050b6a2bf408186d314ae22d45a98f1128ae053443990410102167c379864f0742250c01c8b93053e079e19d81e6873f02242948f6686b716d434983dd1616477c306862f04cd04b638892171e7e033c0968171856e0acc16d84be82770bb432b412d8732485c06787110cb23cfc034813b094205c41ad84d1025a0eb415b8a73038604141ce86d3120a26644f9827d141622ac06e869e873b2a642e4439b8eca0b0a0d7ca13134626e40d78e1c855f123c3778b050ad6421a11dc1af185d073e0d7859283830adc0e781c0835f155c2ad89fc815b27649a2829f015905362e589d880d32a7c03490090e0e04861e3894f09423c5207eccd100f101a60908f5d02462a7c0ad81ab07320054034810d029a2fdc2508703256629cc0f6816327aa047c7f680910de601e409481d9091e0e6c2ca407980f203f20a6c711242e19d406782b705660b6c0ea403189fe253c0399351269e0f7c01880b3029a13da090c139153e01a4086814102b6052c00a81af019a04845fb854709421c1c3818c050476058c0f182970a1a349453984cf0386094c08f83bd0b3e22bc0f0867d0d061a041048653163e1f141768803112611b4930833914c504860668121073a4022090c0cd0e2604e408681410e22196428681211a4a134c0b181e303860eb414b85c910ea2d5c3e48759112208cc5fe8d95197e07740f0847b147906be54f814b002a050409181af17ee1c1c62a81291a9e07b41ab81cf02c907b64a790ce835f2a7c0a58015028204ec04881af09fe0d6a0d7c1230252123c0ec8c6282e3126c0f6413b865a022490b81af019e05c4250813b077a1342034c3330942013c03480cf16324b7438883cd055d0e761e38b848733052c54f4187830e46820d2c1a512d10dd61a18374869b2ea452b855706990e5e1de8be287270dcc09b4385824a279454b8c3686af16d45b7422986ae1a2c0f48228857f0afc99143838b6a051c189401b87aa006a11bc2370d361942000c00102650dfe34384688417082c6eb84690e2d0dc62d8869506e1030e061812886f3038c070804285f7123c76184b301a60bea1bbc59f0cfe3a121b9c48917d50dc6165864e86db19f49264367997209343b5435d8c32185c0b1433f828e0baa19ac2dd25510cc615982b703a20592197cc7309610c9e4a88c6e862b129c75384f70ba61d4a181c2b918bd0b562198435268e43b2163c6c10d76156c780871685830cb48ac8b3129160acc15b82db27a9064e16682c7001905360c9814c855706a40d1887a854b0bf4181886f025e211a13fc3d3076632d2109c83310923f3c152812a82370b7445688ab15ce2ea461c84e1016a034c7fa82d50236084c0fd405980b2196418a8079058101f605b825e80f30d9c92f807900fa005434d84a70d8e16d49a78c4505b209fc8ac865305da016c21d814d0e220aac059431580b203f2160c0a9087d03f621f82c10a521c9486980fd05a60b6c0fd42c18b0a129c39982c10d8e16d49a790da8623157400b4101999a31fa045c5b305ba03b4924810080b3196434985b1008e345c1b080bf166202a2023c5b10d2619440a780150daa02a43638cd1074e0164160808b05da011c89540598b621a4c328814f08da498420b916725ba0a1c02c8e1881cb114424783d910322074410879501ca3c3473a851a861b0f6405e878b10390c2e21881a30b22211c238851886131de440887b719a648120e3ca3711562ea487183d30d0622d43ad802b1d7636c475e8f130d46220c3bc8741038e46da183ca37116a1d6c4598a930c2600ac6a283b31b620f5c182881d102e02e43a78a4504d50c161eb8819103a1d040f2874e83cf28dc4568849092e122459a88b70eb222ac52b8b570c260b0c0f3873d101e02b455285c50cba0eda056c2c303ce42ac05643018912466217ccf131d2d04062d58100850b07fc142883680970b2c01e40458b5a0112024c04b00910bd616d88c6851b003c14640f78d8203da179c6bf158d09ee007827a84f3003c13c404f8942013a121c69d0485026e2d7809a85df14542a640118a2a0042176c515084d053628a814c807b14cc01e42eb8a6a00f20a3c14700790ba629e803c85cb150401e42e38a8a00f209fc13f007905160a2803c85bf14fc01e42d1883200f2167c54300790b362be803c8597108c01e42c78af200f2162c42500790afe20e803c857b239401e42b9894600f2154c49d00790a6637b800f0df90a5637b800f14850a3e3088c32840b1bac17a404980920812146cb49026d03de35d80f6810f021c09b42898dde1292141c6eb167d0a06244852682931bbc0a4427b8a56049213cc3f5012109bea0a811e842b085468140f981f2056a027c333009d01c603882be84db184c873424380fa) (ReplayFast.packedGroup 6 0x3143b281ab1dca0ebc4b48380824f1224258802b13e6155c39f80d31ede094417c40c9824e009400a8489065a022429481cf09aa41ac0538cd123961ccc082800d06721b2c6a2844d115a22cc45588b5116e00741da83b315ce2a4c52b875b0eb212cc05a8ecb038636c406489c7138a0c1c2cf826d031a07b2064c44d20d6029c04c80c90b3e1d942f982c9094e1d42064d06b014e0f7c25386c7019219ec4cd8d3908ed061e2e186bf1252061a0e7c127004a005424487130d9e22b445988ab116a2d5c5738d5315262ea43ad81ad156212c42598db1076602d476581c3037e04140a589c71c4626fc4e283a91d7a3c4c2cf907112e1052e082848909620ecc2598ab1035a2ea452b81cf0b7207540a589f70752197c18381ed8dc234ea0a5cba90912155c39f90e31d76034c55e8f13069a02f495587890d46052a0eaca1513ea0ea432f855721c6297413941cf820a36c42e1826d0d7e299c50a906301a60ea451e8980837f0cb401280890b62107c1cf81d4824f0cb401280890e2600444de812719fa06fa093c011004a27a411286cb116a1d6c00a83a9116e1d644558a5711662a4c6a988ad16ae23e419680890a5241ac0538733067233444f383eb031a042c531855d0ee61ebc0e7865d148a049c3569072839f0e1433c81ca837f089436588ab175222cc54989bd13d223e400a89e10aae338c87190c507a203840dd89e7020e027a0ddd09b083e07e487d41af804a0044196836100e20b0203ecee500f9068e0d79053030f418c423416f80721b2a058c29f030e40f417f8131016105b60c687730f061b3c4568ae70422184c49287f71a924fcca17416b986a4fcc437416983520c6c1be41558d82417c005405389122b9c029414b905a11fa050c0c10569014e41984b30b1e3f3a024caf31bf900960a586470346009408f80530022049409c815b00460434082816902d61bbc244871706ee235c46a88d9058e02843f28d5119420a3c4198d5316fa229425b8519193e01240dd825302aa0e3c48e416b82960aaa0b4c14b0046156c15540258296092c0124053829619f40b78052804b179402981a3021a004409c814b00460094155816919a20494244855b11aa20cc28c8fcf11ae354446d875b175623640ad8129050206b46d881cf1ba6165425883a91e1a25a44b7830b12ee1eb41a481be82d3068c011814b05564434668812880a7068c09c80230cfe047c2d886870d0a19f40868011024a052c8998025055612242ad816b11ae235446d8bab10661d6c28c8c6f081e048c327865714a619cc029816d02d2390c00293d504ce3ddc12281ed025105ae155855b004a04e433f811f17c2050438d80130672024493882c1246e05ac16e81d50ce645420d1c14b0c8e068a0b7c66d0e162acc0b785ad0ca2193c12a8a9b00bd068e0d181050296008c00882ab05123c8c6bc4289804a1b2c45588b515ba1d6c59982888347052c0d1824b8c4e17f20d1caf319a2008c12581a302960abc4f9910d05550abe0a580230c3a35e4155424b8496068c2d8814b004619f434282af05be0a2636588ad106600941558dd50026156c1b98fcf089e0a22157c6cf19a20aba167cb2511f90abe45688330046052c16789bf203a26ec155832d055d0b3e5f082aba2660b8c16790091bbd092e0088225004633444f086cb0ac222b47098833139e29cc196848521120af20d1caf303463344011814b0e2a009438b41a399a2068a123c1d70489068e33e801113d224342d885e500461bdc38a89f725aa068c16f86cb055622cc45588b505aa2c7c5d4875b1eca3af41e8866b1be6092c12381d703ea08244d942df8c1e2dec0f142ab8cfa27a4506890d0bca1b2c45688b3115622d45ab8ae7163e2ea43ad8e451eca3c2475e83d11be6075c0fa89b321ba1d0c40c83d91ec22a1a0d1c3fd138e1c6c367860b0d7622ac22f8a57034509ce75e8f530fed05ae196870c801318d487e81d11e7205ac6f38b190011098e56f89f683170244296822f0c4e062c0b1406989121bbc367856b16b222b4455860b10662b745b48c4d1fb601a2129c6ef0ade115c28c424587c637ca11dc381234e0df210fc5b10c5e07d46d041ed8fbe06840a087ad238e168c2d0837883cf10d4623406f837607aa034c74f00d201ba0e0cbfb0c0906c64b48a450d6106be2448a37116e1d644568ae7035a21bc4c4837d02b2326a0d6c4891c890696494837e834714246ec868c83230af419f4187867a3f120a6c74b0b5104b61f58a9507fd049e155859a824331bc091411d96be098a085c5950b260ea423e82aa820f1b3c4558ba909be0f4c45b8759116a1d6c4568b570612061c0d18b9c81a706a45e940bb858a0e5a034c38f0a31013e2da841b0c9d00fe170803e802300448048547024100e60f18257020900c61bd837d033e0692008c069153e00440668f5d0a1a013c15b821f03864f541cc801500622fdc2a4854709421c0c2678a73075a0ef401c80c9048a0bb4909403983c6005436988ad115620cc52b8ba900724c4c86280d30166049c5cf86b70de62b4c4ea403983c61b4c4598b1f01120c4c1cf81ad020e167408e8ad3007228344d7931100ed00c600880cd009e087c1cc81e30e260adc0e1850d1eba01a4a16871109a6398c2428659075a1b4c1ce88b31156270c50689af2622)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c43083450f8621b407083b51d7a2512023c2a30542011c39e865f0eba09cc01d81008127005c00d8163004a04e414b810d002a0044092812903b20504244815b0d26024c04881a10de60cec291880110a2218481e816917fa2e7c28c8ebb0632220c098842b0fee07744a68ce08127009400b80150022049424481410252076463b8123065a06fc0448ecb03760f740604047852e0a8c15087410e7a1d7c01d8047038607247658273016a0dba023c7550b85006e00b810d0252009400a8011024a12240a081d918ee048c023811f0b3e04e4027809103421bcc00d858a809f0b9c012801500220cb404980891fd24bdc32c852904ee0bbc02780c08127005c08f82e7021a009400a8011024a122419692f70562041403dc0b5038612cc5748aa4808f005c0948025002a004409284890282076463b812305ce18bc34985b1083e07cc3028bf500f60f7405086c7037e43fc91f8651087a0bb200bc025002e024c33685ad0c8e2de407e8581008e00cc489807180e214b404f85d707924024134409f96f216b45df9489074e08e405786510e4a0b62038c32d00e211ca019d0fd03a200cc055404781fa1a4c023814f249e0cb42368de30b11026645a875b11562ea42ab90c501a639e47899168812b0b6c03a4093802e32cc01280150132122400b866d010a16dc049852d0c1e1b2c45688ab116a20cc52b8ba90eb60dcc6a283ad177e243c20781d12626438c8628ebb0aae2f4c1c38177012a25ac28c851b02b20ee437981330f562052049c025002a026424480170cda02142d682f1065a08dc1cf808904d214a400686cf03a2326c32780bf0842105c45688ab116a024c05a840f1662017c4198a570eb60cc419c8151021202f43c187a301ee027c2ca90070a35027e2ab8e2313ea29fc4d54099802e16b453b8011004a005c336808513ce26f44f48a3311562ea452b88b3163e083447c801513c2438c8628ab507a60d346da895d0c3e273c4d4832d052e15fc13440858b5a1a4c10e865104ce42d200bc025002a004400b81af010a241450689e513aa12240b788ad116622d445b8ae71aa61d6c3ac84b31b6202d404c843f19a2016403c810514162d7c3828a530566054472182db01aa22f418c8882813300440128017010a27940b788b50eb60054244858113e600ac2ab8bd301322ee2042c017004a0054042848902de22b457384b3016a027c21f8cd100f21c140b8409f810a009400a8489002e05bc45688b50eb622ac4598a931aa606bc15d85810056041404f80b9015b122437985df07522b9c25883b309662ac40d68ba9106636c4056859f12c621241538741108e1de47af81b101a60c1205cc489115a2b9c25988b50eb622ac5d489d10aae2f4c73c819d02362642056c9f50aae438c8628ebb1cf2039204fc8b50eb61c544fb81030b2a02660ce811a805706bc012802b0da9021600b81af004a0054389801113d208944e786cb115a22cc45588b5116e20cc6a98b530eb61d641d48085087e334402c807913ce09b45af870514a6070c0a88e4326f20adc4c99373016a06ac64493f306320c4408a408587522ea437988f919fa27842ef855721c62e7c2c98519026211f41c780d0805700942c081af0d2616c453980470e0a19d452982390cae0e9c0578de916da306a00bc025002a00440648017120a28344f289c304fa275436784890de60a7c45688ab116a00ac4248ae714ae1d6c04c84b11c5a36c41d481cf071606f40a640178192009400881d5004a005424486cf115a22cc45588b515ce20cc58f8a9317521d6c0d68ab1096212cc6d883b3002e271c11589bb07521bcc2ef808509aa027c4e2859f10920a9c3a083050ef22e0204fc01513761bcc34985b107c6124c87d8bf5081e075c4d2851f21ba04aa042ce23137e322475e8f130109005e012801509121b3c4568ae709620ecc45a875b1b6212cc55881ad116e1d644558a5711662a4c58f8d5310661fa438986f7013e135400b8105015a0ea405c859f07d60c1c07888470eda2e040c686f30f4a208433e83390b1e1ccc2aa84fa81730ecc52b848913ae1bcc53e83a5067605a42ef80b1012a0c6412f40ad93b22854379829f1c81005e01280151b62122457384b309622ac40d68b570e26179434980ad0c3a0ea400b80f10d7e16e42dd9063030e1dcc51e80b90361005e2d88693002a1aec379929b048a18bc0eb8267134e0b0c8ef8c7f21ba0d0c0a8801681e3122457384b1076612cc55881ad1066212414f81550f4e208c2c780f0815b27641238a7c813f1b3c45a875b1b6212244568ae709622ac445b875911562ea452b88b31526354c5ab81a30bca184c2cf814b015a0ea41f5882502aa15b404089d10aae431407081c7013d02b64ec86f30159068e2448ae709620ecc6d884b3156220cc0f6861d075208444e8888910720cec0d142118e7e438c86280d301c20c320f6c48913b21c544fb86f3053e3c4c2168e5e83ab005447c89e9044a26f44e786cb053e22ac0408a571752279c53e869303ae43ec1e890e3048a2782064c025002a004419680890a5203244828a0d13ca270c3678489115a22cc45588b5116e00ac5738a9314ae2ea43ad8759096236c41d4812709aa41ac0538cd10e66041450583390132073c0c683870609073e35f838d0735063604c8d3b0be6) (ReplayFast.packedGroup 6 0x13ba139c00f1ba909c600793da84df003c7124269800a409a133c00f1899098e0078fda84bf003c5b44255801e37da129c00f0fe109460078bec849700147064197800a065a124c0050519091e002863c8477001447f4239801e2c5211bc005265108ce0028cea844300144bc421b801e3eaa10bc00504f5028e00780a2832b00140ca4213800a09e2108c0051831083e002826e8417001499e4209801e329a0f9c005042d07b60028b5a83bb00149b441db800a2bba0eac0052869073e0078d06838f003ca4141bf801e37f20dec00f1c4d06ee00292c8814b00140524179800a05e20bac00502e906be002910a835b003c96f41a3800a42f20cec0051735066e0078fd48327003c834418d801e435a0c5c00f22fd061e0078cd883070014781417f801e2cda0bbc00f162505c6007891a82df003c51f4165801e3f3a0acc00f168105560078b3282a3003c481414d801e1eb20a5c00f0f0105260078848828b003c6454143801e375a09bc00f16e904b60078bae8257003c5d8411d801e2b8208dc0051229045600787168217003c38c4103801e1472080c00f0a3103fe00289ca81fb001409b40a9800a02a207bc005134103d600289ec81e3001450f40e5800a2862071c005144d035600289fa81a300142a940c9801e0bf2063c005066d03060028a10817f003c37c40bb801e1bea05cc005136d02de00289dc814f003c3328cf480bb003c02e40a183260b2c107409f801e184c36688ab15ba22cc5498047115a4f842cf8b57161e027c45b8759014242dc1a593e30e1e08ea050c00f0c263e34027409f801e199c37d82490b85024e00786130d9a22ac56e88b3152622b404983211629024e0078b0f063e184c2cf868927c2295447190d48113003c36688ab15ba05247c687f68107001420f836500c101f6133824480f7003c3308cf480f315ac699407186e2213a02ec55b1915016615e8a72809f003c355404b800a003c02a813703b203fc0944047801e1a2c138403980721b2a020c00f0d9e22ac5d48add0aea137201cc0031159003e002800e805716c4015862f07c60b3455640258572064c012403591562b74456855b0dde375c10587a500a500c63788eb300ae3a1c14f83510f0900ae15c84cd083e13ac7e082c5041d009602582eb028a003200dc2a90175005e4fb856b13d2098c8f5860b18da09d422f81830d1900462448de0801300d43284005800a32cc00440058012009400a8011002e0494244815b021a00146688059035e04e4082811f012210fc03c8a530e0a0544721801b0246058c015886110be1f946a885ff114e2a9425981c500f900ae14b81ab1b62166c0158c491982226c52492da805711f43418779110621bc45392b71d35006e16d82b300f64de2002c025002a004400b8125021a002426a848902b6050400d811f0b3e04e4082803101220684379833b0efe0a2c3d688490f02031c5418a93076a0ecc3f5880110c2210c41a83eb1b620ea4259874f00d6211c15280b5005620743e7886f000a0f5c11f819d17023be45524031804a005c09c8015002204940048489065a0224294906b014e1ccc19c80310072141c18a403982c6048c0b28fad056608844004031804a0cb404480090a5241ac05391cb001a1134399833905e2006c08280170272043408f859f002a0044092848902b61bdc027812303560f3c1ef84a70d8e13f433d84eb124211dc12e8ecb08f212040e1859b00be1e6c430886902a21f941da8759154a00c432f87f4805705040ad8123016e1d94670401b99a20026012801b0056002401c866d0c8e16040fd80708073009400d80170022049400a802b091216ac09281d90012189c6e08a6b00b6066c091814300820cbc1d68f588057009400a8011002e04940ec801b025212240ad810d035e0244379802b023e09fc2cf803902c6185409c804702460b7404f8db11d763af41d4847d00ba197c351810b0426077c801405d8b3e01743f28bab01be241a02ec8511126146465f841110421de201cc017002204940868129004a00540ec802b023e167c13f801b035e0244379848902b60b6c09c80390b02011c09180f500ba10a4339809f1d7a16541d48083033a29140498be910a233ca04fc6f30912218442f885d1aa22eac41981db0966037c4bd8d428107009400a80910de60044092848902b616541d4819d0106024c42888930a321ac4207836c812735445d582fa808f167c13f86f309120cbc63783b510c2217c431885d1756084c6a985df218a0e4432f811c805700ac00dc0170252009400a8011024a12240ad814103b231dc091801b008e02440d086f3067619b409c8085023e52bc117818b02c6252c3ee87e31cba169c57388330eb60c64128812b1f9d011e00b8025002a00440928489028204a40ec8c7702460cb460b813902c60a5c33685ad011209a404285290386047c32780bf03c20d742078b3104120ce43e187c11066295c68985188037005c0948025002a004409284890282076463b815b021a006c0b1813903c6024c08f859f03c209fc04f80470341027e08f81e10912056c096809f0cbe042c4308d510f8a12c42df8232813f047c096812904fe07842cf8297091231dc43b86810e62027c4a380e306f21dcc0e2875d117d027e094811f04fe167c244815b02fe252c42487810436)) (q (ReplayFast.packedGroup 6 0xf841ee813a810f00bc0838bf30292053400886cf115a2c3c05f8659122e0eb4043414d805e3634083414980b200ba09ac21d0cb2035a089c0a92891041e0e386ce81af1b3c4568b0f017d02b61548a7281330b6c10f4017802e2882043c6cf115a2b9c58784b1271a0c744e7408187a624d43cb8b1a80cb1b4445688ab00ca0522001cae7014e000c4f4406594ae2ea4271402f805e005404380650236039405b80f101ee185c36988ad116a22dc573875b0eb2091c04080f5091236c477283a90b3625ac5d64081858e019401780b701e2039408d80150182026407f829f01010266032802f016e021c07b80e501e2185c369801501824fcc25688b50eb622ac5d488b31aa6046c0a680d5091e43142ab90e301a62ad41e98fc90502035c083873d03610196017801502da026436788ad15ce2c3c05f86590b5a01940e8811280cb05b40178015010e1b3c4568b0f0b5a02fc32c920f1156295c4598a9302d202a40b58161015a019421f8749046619f41038d4106720652032c6cf115a2c3c0ea8065191102b65ec89d881330b1c0b64087805e083c07280f10c2e021c00a822f045203d40528175000a22d415d83690eb603546d88098810f083c07280f1005e28cc45688b3115622d46a98a930eb603040728617016e005410980f50912021c15d81350159084e0668691046205d2107c0a90426083c0178015045205a46fd88ad115622d45738b0f1066295c5d4875b017e196411e9161241e185c03d823f014e4c4c03282b5040a0d9c78685a50be108fe2d685070e92081c18a423d817e196438982dd01360da467e8015241e019418b8101200a0ac2114c0cd0a1a128478f421589121c8a01cc90d007227a2109c20f01f6071e4568b0f038d044e2f083ad1642044a107c22f02db04145ec821282d705a4367861b115a3cb44d3416995ea0a92089cf89139d00be01780e501c6067416f40899f6a22aa017c023005e022448489d7142a0d543674089805e3cbc47a89d90c2e047403d80eb06920222017c023041e044c2e6802f023a27644e38bd90c3626cc30f93491339044e089802f0b5a02cc0b481a30d9a22b44558ae7161e2b74053816b17b205b20d1c60f0c36185c11e89b282db274496989d904e20bfa0b5cf23242905a601780b31c161b344558add04a21c5433f81a282c33cbc4d341139e5e275a059c2b916f1029e16788f881270d644d9405d8c362712027c2b9008f026c363402f805e011c07280b701c6030430986cd11562b740dd8e12805f00bc02380e5016e038c06080f50c261b2c45588b715ba1d641a9907504ea06740b4816c808f011c8a080fb115a2d5c5878ba528264b8c9bf859f115a2c3c05f86650cce22d43ad88ab15ba22cc5498d6104ee02fc4a88a6c808f080c36788ad161e504c9718613161e02fc971865b28262d5c5d2809f26fd00be26a8047005e02cc07d9141115a22cc4558b4b16ae2a4c56e8ba5009e024c4eb89bb13be269c4ea895f12ce050c02e8a54809f450407d88ad16ae2e944558a5711662a4c5878113009e286c4e6854f137208542cf829f014e260c4b38ca914fe1d0c22f834e809f450407d88ad16ae2e944558a5715ba22cc549804f141626bc26089c2809f2c3c18f804f138a1184053898320ea0a7c13c856510f5013e587831f009d044e8a080fb115a2d5c5d288ab15ba22cc54989d71376277c4d389d512ce050c13a8a55018f0c9411c402f8236039405b80e3018203fc0d786130b3e0a7c11486cd115a22ac3f48add14ae2c14085815920ea015c743806b0eda044c37287cf0f5209f4017823f15a502ce02382a717b21a4406386130166286a063c9c326922662059cf3d1335024e36688ab15ba024c5098a711385024e36688ad16ae2e944558add0046024c2ad8460808f031c08d80e5016e038c060859f0c261b3445988ab116e2a4c56e875904ee011c83a8847016609940b580f6818f02cc8a080fb115a22cc54988ab15ba22d43ad826517b22d5c5d28b0f13ae277c4ea8991008e4f849f7832681670b6c24d894f0d8e01cc1ab934f05ea02cc0b080c6860302a436a42ff831a062c02042fd857229ca17dc26305c10be6510924713ed00ae077802a85ef02a405842ef8b3e51ec0a588c2829b02a421f40018912179467b81150cc2198c46b88d50ede1d340a68833055e1ea40b281010d2e0e540b980010b5101e64fb899d00f2271a033ce3300cd0bb619c82aa85c7064c4238aab0e850b86264807b10f5054e15a90c502a62f4a16fc11d01e10b5605f88c31012040a165c1bb03e1013e587898320ea013a164c0d5047647aa00fc35f003d012e0258124840b22b458782051b6d0b1e2508b78858b0b94174805e858700341f38b548583060408040b1965641ac60682070329003e00780b080a7003c0294049801e0122114c00f04510ade00787fa856b003c5cf40c3801e030a002c00507250ace007830a855f003c18041f1800a07c2155c00f1ae10a9e002937a81cf003c07340df801e037a152c00523890a3e00293aa810f0014043407f800a01fa030c00500c1044e0078112836f003c0db428d801e0bda145c00f0651057e007815e8513003c1f74259800a0962140c00f0bbd09fe0078cf484fb003c1c5402f801e00ba13dc00f27a509e6007905c84ef003c3444275801e) (ReplayFast.packedGroup 6 0x16c07a803f0072038c02f80b90d9a132414b88ab116e2b743ac826304c21dcc5229073067201a441b80d480bf000c007803901c6074c06a856b00be07c201fc00300b603d406080f102120054071803f01721b3414b88b311562c7c56e826300de035411b825f04ce20943b08d450b7e00ec03b406f85ba0bf4840403f80060054071805b01ea030415d80f1040601b406a8237014a22cc4558a9315ba097c1338263104a1eec6a285b9007e052c13480e500de2d8a036c01505ba000c17e8e9f01ca0ce4124405b85ba033434888e0808f016c80c804680bf0bb4938405d93e615ac0df404780421a5c6ed800c80730d842bd852900fd009e0138104806b0d1c08e402f941a28543338a54804f08bc00cc0870125004613082fa8007011c44e802f008e00e40088035004e006408486590d9e22b44558ae7161e20cc0018add014e0a643308663017a040c0428022807300645578035805e011c02e8217004e00642f280a9001e0bc401c860f0456025c3678017006a008a01cc02f008e017410b802702121b2c01c88ad115622d414a8ae717521d6c09389c280bb011c44e8047004e0064054800f0cb202c42d8802301de078c6bc867d00fa1942023c04701ad01361738074808f013400c804706060054011802f004e1b3c0838177115a22ac1268ae7161e2b740539187036e0c94171404d8032011c181801505f1011e06b80150046003c00c804d02e6011c15c80f31dc1011e01782170d9e009c45688ab116a22dc5738add14ae1d6c3ac924702aa02dc4df402f845200bc06281e30d9a22b45878db7001e006401380c503c619642d8802104720c5c69293d5011e2f72017c05f001d009e00c80a9001e011c52580890046009c923806c804f009c02e800f003203840548a4b0112008c16e86cb11562b745828e11067219f40fb9222804f00bc00c804714960174008800f0152022401181e30d9608e44558317004d017600c805d01170af462f405d801e00640708047149602a4044802303c61b2c4568b0f1a32013632c8070808f00fc00c402f8032022c143401982120064026802f00ba004402386cf113a22b445a8ae7161e20cc001875b014e0a643308663014603b405ec10919360574028876b104e1e1c71d80bc81db27844f389bd0dc22192051c9a9134a26c405189aa808f08bc026805d0032041436580f9115a22ac45a8b0f10662ea43ad804680bb00bc00c801500461b3c455810715ba0d1c0d6402f809a00640548109001e0224011805d013608bc01786cb115622d456e875b282e03b401c8e110d46333a076c00f01520064044805d013608bc0178023282e006400780a90112017419a83c901361964076819917b503b600c800f0152022401181ad0672017411783350cb20af404d82dd12260afc16b841501d902261b0836b1a2e15ec6de405d804600649238220809b08a400780190d9e22ac02f88b50eb62ea44568833161e2d5c0828089008f003c17882591b6e0ad40a982990aae123c0ab87a9049a0404217874c803302a400780190162008a00cc04700321b3c4558d59020d011e07d82648033044400c82b9008e005401180fb009a13540a4811300ba1b3c45688ab116e06dc5738add14ae1d640ac80b68223006415c8047002a008c02684d50d9a22b445588b715ce2b7452b8759037a041c08881430aca02da088c9e913ce044408e410791562b744568b0f11e2271c0db818b04c6063417140fb845e0062026c229003302a4007804d01f602c408281090046076c2ad83730d960aac0738039036e045c00c83490cc60b8207dc04d020a135400a802303b61b2c0db88ad115622d445b8ae715ba295c3ad875902aa02dc0f681ff050a074c0fd40b782120d1c05b810a809b02a400780cd006e09946078f2702d6111432c810701f6454c7bb80b111564f540118add009a2f841c1400b87a6002a0b5c0370515053615e8b7880bb01744d24149868e0fec30d89a4822726a430d89e6820726f481b89e081c30d7c2bd405f819a0aa4286942d099e0b9417483bd00be051c12e40c585ce404c18b81768093156c02440b7818a0612044c14d121900be0d1802f1429021e30b9268805f068c9344013862e08e2007c02f001e04ec009400f8026005404380b7023600bc2f280c1011203fc14f80f103e628dc45688b3115622dc3f48d5314ae2ea43ac810301aa123c13782810b42060c14783a503ae003c07090fb063625343a283d1148a418c2b48dd0820700bc08980128113030400a811b0bca095c05c8fd7115a22ac4198ba919a203542478281091e155c87181032542040202bc3391609004e04380e3016e00bc00985ab0c4e052402b80ff035e0a7c16483e31e82182433e81d70411015e0a4802f0026021c07880e3016e025405c808911f5004e02b808701e2030451b88ab15ba038c00980b680af021c07880c1146e22ac52b8add01c602dc017816b01fe293c02b867d03ae09145e780d482d7021c07880c1146e22b407188ab15ba02dc7de88b70eb207cc08d802f013202e405680f5033a384c14b8e8b02b20e04839817b108e1dcc4378a45076a17fa0b4c3e305720b343ce4041890e010203cc0791441058632c8214829b2b6c4994107938e0a544e14087805e041c043813b802a189c2d58693046a379485a86030a42))) (q (q (ReplayFast.packedGroup 6 0x3942cf80f1000603dc51b88b50eb622ac5d488b315262c7c4568b570236003c9f982f7001a035405c848f21c6034c8628fc9156a0f4c0b7809d1289003600a800301ee003c17b80d50072003200ec0e501e228dc4558add11662a4c0718269023a2df408a83390476075c0dd813d05b1003639f80fe801300340dc8008801b003402c8008801b007400f400980120a2c00480030d9622b45ab8ba5116e1d644558ba911662a4c58f800d002a00dc0138999135e282c50689f32622062c03d8fc9156a3fcc996876b03ca077c3d981cd2085009e00680370d9622b45ab8ba5002a199432d8a150b3e08144fb400d8d9622b445588b5116e2d5c5878add0eb61d645d280030496008c0d5828d011a09c41318a148013003400a8009003b122400782f10d9608e46a288ad064a0c8c00e8ae7161e20cc85780bf086a01443a688270f52066c1c480668013002400fc9e9052a2792006c009001a08840ed86cb115a2c3c573827b090e2d5c5d288ab15ba22cc54980bf04724ce40f3824d04ce05fc4aa8041005e1a1c704400d801a1b344568b57174a22d43ad88ab15ba22cc5498b0f017e07b4587800304964ce40de8347031a159c2b28e09035618cc017400d80061b344568b57174a22ac56e88b315262c3c573824b0012076c00782db003e364c006844d004e122485980bf1f12405c1269339086a09843fb802f04c61dca013c2db1b26007c00684a7004e009409f814704b61114068402785720b6c00f8c7d01420032004c27f0006002433086630cb626644828a0b004e27cc36588b3115622dc5498add14ae2ea43ac8035002a123c7e48ab50072270c10c80dd0bd20f4c03282a1054625c449a82911fe500e600782db050e130c1b0859d03ae01fc33e81fc806b196c5de8a0a804f002432d8a0b001e009c01b81ed006a4ce2004c009002a243450a8a0d0cca167c01b89f7040a1b2a01bc2f7001d009e24d82db0d8e04f42da835705a601cc0874009840628545069339121a027a001c00301e200240f980270c46013405c4009800603c4007803901fe0024027803f008e035402f88b31156354c58f8add175240dc071803701ca013405c820b1b2a115411480f51b0228f404290190cde3b6c0658eb8806f011c02f88ab175222cc58f8d530006035401f804f001200e407f80f102122d7c01b80b900ae082a027c009000600e432c804f00be016c04280e480bf000c052405b8006011c06a8037017200fc004803901fe03c408d8109116622ac1118b1f17521a0c02bc681190208a401d80f50eba36043b9404f8006011c01f80390592038a023ccb3001100fe00180090072005401f80e50606035405288ab15ba013a01fc00304760b7c0714037845e0026001803901fe03c406086cd115a22cc45588b715ce354c58f8add17521d6400480b9007e082c6ca867d08aa011c06a804f0e26005402b805b00be03d42b98d81006e072408c405f800603c400480b900721b3445b875901fe030445588ad106622cc6a9803f0416365422a8add052e19f402380d5009e0054247805700b63a2c18b8381163e34940e1839d1db60aca02dc71306860d1451e4057800600e436688ad16ae22ac56e88b70eb2002405c803f01e222cc6a98d95041619f422a804701aa295c54980c101fe046c0f08aa500ae05445bf81c5068a0a8c040404f81fe04ac0714047800603c414b800f009e011c054906a80af000c07888a71b1210c401b404f81fe0054071823b274204b201fc003001202e401c86cd116e1d644598a93018203fc078865d0cbe00dc19c823b00c203942cf8197195100de00180f1052e046c00782f11d1641cc3fa4009800600e436688ab15ba03fc007803f0012035402b903701ca020c0714009801200fc101800300721b3445b875911662a4c6a988ab115a030407f80f10236003c01b80f50912013c02d80e501522dc202dcb570b3e1abc5528d89029605c41d982a10e961d043da83752156072a027c03f000600e436688ab15ba011a004c03f000600e4366800f009e002402b808301c9015e01f800301aa123c01c86cd11562ea44598a93018203fc078811b0b3e0fac0a582a105461a4407a8d81126a0bca004c03900061b3401f804f001e196406080570b3a167c07286930012053a02bc03900061b3401f803701ea122407880c10cbe1974456883315ce22ac07f817102960a846a284b304a6141c2aa8314809f22ac56e8003008f03fc5f080e2807f000c01c86cd11562b7407f801501c604b40dd800300721b3407888ab15ba0054071823b023a0394085867d1b9100e6001800f007e013c19a809b00ae1b344598d53041600e413480e1008d015e117804f85ba000c007804f0072038c02b80d50ad6016c07a82ab067239c463640578006003c01c80e305ba03c474f8339023a292c072404f8006030401f82bb01e2042400a80e300da035402d8237014a22cc455817f1aa62c7c5498add04c6099c41287610f76013c05c820b052e077401d81ee809f0b740078203009e07d40708d9305861f62027c03f0576000c13480e516c609b40d981ea807f0b74001800f007e00e4071804f01aa02942b588ab05562ea4031404f8006003c01f803901c60b7474f86cd11562b7402b403f807e013c0458003002a0b2c071403f800603c408d800f0182) (ReplayFast.packedGroup 6 0x1ef4018400d800a000c02a800d0016004c00791b50281003e00380050006002c93881f5001e0ce412080db0251004e0018091001a043402a800b002605040d08005003a00247a687cb1e7604bc09881a50511004e04c8006801f001c001818f24e100360018055001a001c001800b0132003c01580550026230c4668add0eb60042009c00500163462007c007003601cc0a3800f04ba0b12006c0050006001c04c802b001602440ec8f3a8017007400280070006196432d821d0219001e001801d000a002400b8125000e00340a0811f0b5a004c0b1835d03c2007c00a8a770252008c05f88c911961f7c6508d530c8a4e7c5af8455004e209449e82b7001617ca013c003001a05041a282008047000c002801d000e16b40068167003e29dc1788163023e0d740018009003a001433086630252005c0928015000e16b40068141023e076462a80e70ed61fdc3b087a3007632043e182af00a605cc294401f8006007408f800d0282058c0f0835d00aa05f433f82550e42042a009c0050006001c2d68017024a18d45968a2f0cb20eb400f80130029007e00e80050006003408f805502fa19fc9ab4017858e001e0048003000a00740068141023e04340bc81050cb6167c00a8017024a0adc0c380bf05460a841d983b51192232c46180071942354c1358809104e1abc0218411000a12241609492802f000c2568017003e058c0018005003a00240bc80150252123c08f810d0b3e196c082800d028207642748283038a030c0c387cd07120a8c113401f802e000c0bc80150252123c006814103b21a4463b8122802f000c0bc82f70006001400e800902f20054086865b020a00340a0811f01220684a3d831d06761f2c17788c91196230c0e787e51942354c3f38aa50d5e03240da8894801b0014001801d0046047c0068017017e232c6a9801f01220d842d6824f02c64e7c33e807e803f000c006801f024a02a421f8003000a047c09481d917a1005e00180050cb2007c092800d0046047c054843f0252076400b8bd10121007e1638022801b00740018005023e015433f8023001a009c1ae82db1e72007c18b86a505a5009e00e80050006047c02a867f0046009c5758d191186233456e875b01660042013c01d00060024002811f01d6049433f80230b6e1984659812903b230c407388d70ed635446508813053a311a006c01d0006047c02a867f00461e7c001800504520f2ca44829b025230c446d875b0019008e0028003003a05e400a811f021a167c32d81050576486c46488cb119a2eac6508d530eb62d7c011812903b2003435790c51b66037c08487688047000c054843f02f1007e0e8879f045e069a00ec003027100660018005024a04b415788d480273e246a888c9017d00460018055025207640258cc9026d003e001817d0552015400781470021003e00282a9062e454c5db8555003e0642006c00303b20482004c00302b5001607e8003800a003400180f103e6188c00480b880070034002860f001e16ac00186cf115a2b9c587801302c202fa009c00d0116003a001c013000600b40024013801e2fcc006400f8006078c002400380060034041800e8007003409a80028013352c1df800f03a2003410e8d4b088e3ddc03a80050c1e0ab2001c005001a026400182250d9e22b45738b0f0012004c68c8f890b7a0122009c00d013200ac0134009845a284a001c00d000a02640018df100261b3c4558add175201e430e8008802702b400640119b4e0c3c5a182ea801b00340028011003208340e8801309120014307800f1c0245b47bb4013829a0032008c00d000a183c001800f16020cac067833103120062006c1050009002602e8a12800b0034002800f0012317c001806106c2303404282430cde02ac8a983308013004c07880e5000603dc0088a3311562ea452b88b3152622b4006801501ea122408d8005001e116400480d521be2ad400b80ff01ba42442f4806507a605c415087650e821de42f740138022003c0068015000a000c2d680230d9a22b445588b5116e2b9c52b8b530eb2004c19880b529160c3c19c8c0d089a29dc05390af13ce264c4de89e91922031c00e807b204607a443d4023801a0014001800f1966005c33791531e7211cc1f98fec802f2de41b085ad0066244c03f82d90a5201140574011858e0012006c011001a005c07a80e3000a03c46c6808b00d2035200bc00517e60046006826901c6001465986d311562b740dd8114801b008c002800d1b1a1794045802f002e000c36688b516a63c444558add018e0042017c1b9001900460c58010804f000c45a8b531e221d6c4558ba915ba22b45878e8304c6062c139808d03520b8a00fc2e905a200f2006c02300121b344558add115a2c3c5a5800d121227d450a826704c6062c962814505c5003600480030d9a22d45a98f1111562b7445b87590eb622b4587801f0cfe00340018deb1329007e001800d13390076001819f068a03641be8317016a0cc2006c27103560a34046400999660016001800901ee003407a86cb116a1d6c4558ba9003a005400782f7000a39e406a401d8012038c00680f5000603dc36788ab15ba03c413188b31526354c4568ae701822f2413981930ee61d3c40e805901e2038c08d80e503e209a44528c9f0362135c772400d83720024060801d002a)) (q (ReplayFast.packedGroup 4 0x40dc46a88dd161e20cc3ac90730526003c0928019043619f434b81650e9a00040b987a9054604ca00bc003000a004c0948015091e01542b58011001a005c32c866f01b60b548a99084802f001c0088021001a189c48b80e907920efc1af91530969005602c8006802733440034011800e003409d800301220014001800700aa00345f980590ab60c74590804b11863d0456e867d0e390036003800d0022004c60687b1001a002c009801106c20d8c0fc4013800e01840064011801a0c04003400d801a000c00e800500120154086800b02c6156c00780290249003e0dc8006801b00140038003001200740058163001e0a5c0068055021a196c0f18d191192232c46188cd119e1f146a98add0eb61d6465f8d95002219f4343824503ae004c0be90dd1309004e00383e30b6205a47a3807104220092007c0ad000d003600e80050006024402a810d0016058c1a0831d02bd002e003800d01060014001800b012202fc46487df000e000c00686930b622e8c0a0862f038100360038003000a002c02a800d0c5208740e88e012032003c0a68f77016a033c5e38124801f00140018007001a02540a08055001646d40038003000a00740068091063a02540a080550016080c05d8f4d0f963cec46488c30d0e1a140c087df15ba1f9c3b6806b0f52) (ReplayFast.packedGroup 1 0x3800d00220004349806106c60d949114001800600140038009003a0044178800d0b6e002c0b185b100aa0a5c0098129002a15ac00b814102fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471393 : (runProg 6 (evenMask 217) (s2471393,get4 s2471393 0) p2471393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h58 h59 h64 h81 h89 h90 h100 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u81 81),Z4134,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u100 Z1841 100),Z2639⟩,⟨⟨Z315,Z3792,Z315,Z315⟩,(R u71 Z1150 71),(R u100 Z2038 100),Z2812⟩,⟨⟨Z522,Z3921,Z522,Z522⟩,Z1452,Z2252,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4009,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2424,Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3663,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,(R Z4164 u120 120),Z999,Z999⟩,(R u117 Z1890 117),Z2662⟩,⟨⟨(R u1 Z385 1),Z3837,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1231 57),(R u121 Z2100 121),(R Z2857 u120 120)⟩,⟨⟨Z577,Z3941,Z577,Z577⟩,Z1491,Z2303,(R Z3237 u59 59)⟩,⟨⟨(R u48 Z746 48),Z4030,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u65 Z1679 65),(R u57 Z2496 57),Z3439⟩⟩,⟨⟨⟨Z188,Z3716,Z188,Z188⟩,(R u6 Z1065 6),(R u70 Z1946 70),(R u117 Z2732 117)⟩,⟨⟨(R u90 Z450 90),Z3871,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1336,Z2150,(R u57 Z2928 57)⟩,⟨⟨Z618,Z3965,Z618,Z618⟩,(R u32 Z1538 32),Z2362,Z3319⟩,⟨⟨Z814,Z4068,Z814,Z814⟩,Z1724,(R Z2562 u58 58),Z3508⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3760,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),(R u7 Z1978 7),Z2767⟩,⟨⟨Z490,Z3897,Z490,Z490⟩,Z1409,(R (R Z2193 u44 44) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3985,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1573,(R u48 Z2388 48),Z3353⟩,⟨⟨Z907,Z4113,Z907,Z907⟩,(R u100 Z1778 100),(R Z2592 u122 122),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z973 u28 28),Z4139,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u100 Z1849 100),(R Z2644 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3821,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u57 Z2070 57),Z2823⟩,⟨⟨Z527,Z3927,Z527,Z527⟩,Z1462,Z2259,Z3204⟩,⟨⟨(R u71 Z717 71),Z4013,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1647 1),(R Z2430 u112 112),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3689,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1003,Z1905,Z2677⟩,⟨⟨(R u65 Z399 65),Z3854,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u90 Z1306 90),(R u121 Z2107 121),Z2869⟩,⟨⟨Z586,Z3945,Z586,Z586⟩,(R u90 Z1512 90),Z2309,Z3257⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4037,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u65 Z1685 65),(R Z2511 u53 53),Z3446⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3722,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1074 6),(R u70 Z1951 70),(R u117 Z2739 117)⟩,⟨⟨(R u90 Z457 90),Z3876,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R Z1347 u28 28) u59 59),Z2161,Z3052⟩,⟨⟨(R Z627 u69 69),(R Z3971 u120 120),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1543 32),Z2374,Z3324⟩,⟨⟨Z858,Z4074,Z858,Z858⟩,(R u100 Z1731 100),(R Z2567 u58 58),Z3515⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3764,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),(R u71 Z1994 71),(R Z2776 u53 53)⟩,⟨⟨Z500,Z3903,Z500,Z500⟩,(R u90 Z1416 90),Z2200,(R u57 Z3106 57)⟩,⟨⟨(R u70 Z674 70),Z3993,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1579,Z2393,Z3373⟩,⟨⟨Z916,(R Z4119 u120 120),Z916,Z916⟩,Z1786,Z2610,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z4151,Z979,Z979⟩,(R (R Z1875 u5 5) u53 53),Z2648⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3827,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1172 32),(R u57 Z2078 57),(R Z2832 u53 53)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3933,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1478 u125 125),(R u100 Z2269 100),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4018,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1655 1),(R u48 Z2444 48),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3699,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u6 Z1918 6),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z412 65),Z3861,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z599,Z3951,Z599,Z599⟩,Z1517,Z2320,(R Z3262 u123 123)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4042,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1699,(R u121 (R u117 Z2525 117) 121),Z3489⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3737,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),(R u7 Z1965 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z469,Z3880,Z469,Z469⟩,(R (R Z1370 u89 89) u123 123),(R Z2168 u122 122),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z633,Z3975,Z633,Z633⟩,Z1547,(R Z2379 u112 112),Z3331⟩,⟨⟨(R u90 Z886 90),Z4080,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1746,Z2577,Z3528⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3778,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R u117 Z2786 117)⟩,⟨⟨Z506,Z3909,Z506,Z506⟩,Z1428,Z2214,(R u57 Z3118 57)⟩,⟨⟨Z682,Z3997,Z682,Z682⟩,(R Z1584 u96 96),Z2398,Z3380⟩,⟨⟨Z929,Z4123,Z929,Z929⟩,(R u100 Z1828 100),Z2617,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3644,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z991,Z4156,Z991,Z991⟩,Z1883,Z2654⟩,⟨⟨(R u1 Z376 1),Z3831,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1186,Z2086,(R u117 Z2846 117)⟩,⟨⟨Z561,Z3937,Z561,Z561⟩,(R u32 Z1483 32),(R Z2297 u46 46),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1670 65),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3433⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,(R (R Z1051 u69 69) u81 81),(R u70 Z1938 70),(R Z2695 u120 120)⟩,⟨⟨Z428,Z3866,Z428,Z428⟩,(R (R u90 Z1321 90) u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z610,Z3959,Z610,Z610⟩,Z1534,(R Z2327 u125 125),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z804 1),Z4047,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1716 u36 36),Z2547,Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u7 Z1973 7),Z2753⟩,⟨⟨Z480,Z3884,Z480,Z480⟩,(R (R Z1374 u89 89) u123 123),Z2183,Z3097⟩,⟨⟨(R u6 Z644 6),Z3979,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1553,(R u48 Z2384 48),Z3339⟩,⟨⟨Z900,(R Z4086 u120 120),Z900,Z900⟩,(R Z1769 u36 36),Z2586,Z3550⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3786,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),Z2011,Z2797⟩,⟨⟨Z513,Z3917,Z513,Z513⟩,Z1443,(R Z2220 u123 123),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4003,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1601 32),Z2419,Z3386⟩,⟨⟨(R Z945 u81 81),Z4129,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u100 Z1835 100),Z2621,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,(R Z4136 u120 120),Z951,Z951⟩,(R u100 Z1846 100),(R Z2641 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3816,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R (R Z2061 u112 112) u120 120),Z2813⟩,⟨⟨Z524,Z3922,Z524,Z524⟩,Z1454,Z2253,Z3198⟩,⟨⟨(R u7 Z703 7),Z4010,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2425,Z3412⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3665,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z4165,Z1000,Z1000⟩,(R u117 Z1892 117),Z2665⟩,⟨⟨(R u1 Z386 1),Z3839,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1232 57),(R u121 Z2102 121),Z2862⟩,⟨⟨Z578,Z3942,Z578,Z578⟩,(R u32 Z1496 32),Z2304,Z3245⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4031,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u65 Z1681 65),(R u57 Z2497 57),Z3441⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3718,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1069 6),(R u70 Z1947 70),(R u117 Z2733 117)⟩,⟨⟨Z451,Z3873,Z451,Z451⟩,(R (R Z1344 u28 28) u59 59),Z2152,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z619,Z3966,Z619,Z619⟩,(R u32 Z1539 32),Z2363,Z3320⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,Z1725,(R Z2563 u58 58),Z3509⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3761,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),(R u71 Z1988 71),Z2768⟩,⟨⟨Z493,Z3900,Z493,Z493⟩,Z1410,(R (R Z2194 u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3986,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1575,(R u48 Z2389 48),Z3357⟩,⟨⟨Z909,Z4114,Z909,Z909⟩,(R u100 Z1780 100),(R Z2593 u122 122),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3623,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z975 u28 28),Z4147,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u100 Z1850 100),(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3823,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,(R u57 Z2072 57),Z2824⟩,⟨⟨Z528,Z3928,Z528,Z528⟩,Z1468,(R u100 Z2263 100),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4014,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1649 1),(R Z2431 u112 112),Z3420⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3690,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,(R u6 Z1909 6),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z403 65),Z3858,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u90 Z1307 90),(R u121 Z2109 121),Z2871⟩,⟨⟨Z590,Z3946,Z590,Z590⟩,(R u90 Z1513 90),Z2311,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4038,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1687,(R u121 Z2516 121),Z3449⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3724,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),Z1952,(R u117 Z2742 117)⟩,⟨⟨(R u90 Z459 90),Z3877,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1353,(R Z2164 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),(R Z3972 u120 120),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1544 32),(R Z2376 u112 112),Z3325⟩,⟨⟨(R Z866 u26 26),Z4075,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u100 Z1733 100),Z2568,Z3521⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3773,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),(R u71 Z1997 71),(R Z2777 u53 53)⟩,⟨⟨Z501,Z3904,Z501,Z501⟩,(R u90 Z1417 90),Z2203,(R u57 Z3111 57)⟩,⟨⟨(R u70 Z676 70),Z3994,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1581 u96 96),Z2394,Z3375⟩,⟨⟨Z919,Z4120,Z919,Z919⟩,Z1789,Z2613,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3635,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z980,Z4152,Z980,Z980⟩,(R (R Z1876 u5 5) u53 53),Z2649⟩,⟨⟨Z368,Z3828,Z368,Z368⟩,(R u32 Z1174 32),(R u57 Z2080 57),(R u117 Z2843 117)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3934,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1479 u89 89) u125 125),(R Z2272 u112 112),Z3211⟩,⟨⟨(R u71 Z727 71),Z4021,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1656 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3706,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u117 Z1034 117),(R u6 Z1921 6),Z2688⟩,⟨⟨(R Z417 u89 89),Z3862,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2884 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3952,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1525 90),(R Z2323 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),(R Z4044 u120 120),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1701,(R u121 Z2528 121),Z3491⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3739,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u7 Z1967 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),(R Z2169 u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3976,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1549,(R Z2381 u112 112),Z3333⟩,⟨⟨(R u90 Z889 90),Z4081,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1760,Z2579,Z3540⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3780,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u71 Z2003 71),(R u117 Z2787 117)⟩,⟨⟨Z507,Z3910,Z507,Z507⟩,Z1431,(R Z2217 u123 123),(R u57 Z3124 57)⟩,⟨⟨Z686,Z3998,Z686,Z686⟩,(R Z1585 u96 96),Z2399,Z3382⟩,⟨⟨Z931,Z4125,Z931,Z931⟩,(R u100 Z1830 100),(R Z2618 u59 59),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,Z4157,Z992,Z992⟩,(R u117 Z1884 117),Z2656⟩,⟨⟨(R u1 Z379 1),Z3832,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1213 u96 96) u120 120),(R u121 Z2093 121),(R u117 Z2847 117)⟩,⟨⟨Z574,Z3938,Z574,Z574⟩,(R u32 Z1484 32),(R Z2298 u46 46),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,(R u65 Z1673 65),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3434⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3712,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1057,(R u70 Z1940 70),(R u117 Z2727 117)⟩,⟨⟨Z434,Z3867,Z434,Z434⟩,Z1322,Z2144,(R u57 Z2925 57)⟩,⟨⟨Z612,Z3960,Z612,Z612⟩,(R u32 Z1535 32),(R Z2328 u125 125),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z806 1),Z4063,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u100 Z1720 100),Z2551,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3757,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R u7 Z1974 7),Z2764⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,(R u90 Z1403 90),Z2185,Z3098⟩,⟨⟨(R u6 Z647 6),Z3980,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1560,(R u48 Z2385 48),Z3341⟩,⟨⟨Z902,Z4087,Z902,Z902⟩,(R u100 Z1774 100),(R Z2588 u122 122),Z3572⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3787,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u48 Z2019 48),(R Z2805 u120 120)⟩,⟨⟨Z516,Z3918,Z516,Z516⟩,Z1449,(R Z2221 u123 123),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4004,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2420,Z3388⟩,⟨⟨(R Z947 u81 81),Z4130,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u100 Z1837 100),Z2623,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3618,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z4137,Z952,Z952⟩,(R u100 Z1847 100),(R Z2642 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3817,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),Z2064,Z2814⟩,⟨⟨Z525,Z3925,Z525,Z525⟩,Z1456,(R u100 Z2257 100),Z3199⟩,⟨⟨(R u7 Z704 7),Z4011,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1640,Z2427,Z3413⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3666,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z4166,Z1001,Z1001⟩,(R u117 Z1895 117),Z2675⟩,⟨⟨Z391,Z3840,Z391,Z391⟩,(R u57 Z1234 57),(R u121 Z2104 121),Z2863⟩,⟨⟨Z579,Z3943,Z579,Z579⟩,(R u32 Z1497 32),Z2306,Z3246⟩,⟨⟨(R u32 Z751 32),Z4033,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u65 Z1682 65),(R u57 Z2502 57),Z3443⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3719,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1071 6),(R u70 Z1949 70),(R u117 Z2736 117)⟩,⟨⟨(R u90 Z453 90),Z3874,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R Z1345 u28 28) u59 59),Z2154,(R u121 Z2942 121)⟩,⟨⟨Z622,Z3967,Z622,Z622⟩,(R u32 Z1540 32),Z2365,Z3321⟩,⟨⟨Z849,Z4071,Z849,Z849⟩,Z1727,(R Z2565 u58 58),Z3510⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3762,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,(R u71 Z1991 71),Z2770⟩,⟨⟨Z495,Z3901,Z495,Z495⟩,Z1411,(R (R Z2195 u44 44) u59 59),(R Z3103 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3987,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1576,(R u48 Z2390 48),Z3359⟩,⟨⟨Z911,Z4116,Z911,Z911⟩,Z1783,Z2594,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3629,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z976 u28 28),(R Z4149 u120 120),(R Z976 u28 28),(R Z976 u28 28)⟩,(R u100 Z1851 100),(R Z2646 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3825,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R u57 Z2074 57),(R Z2829 u53 53)⟩,⟨⟨(R Z549 u44 44),(R Z3931 u120 120),(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1476 u89 89) u125 125),(R u100 Z2264 100),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1650 1),(R Z2432 u112 112),Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3692,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1006,(R u6 Z1912 6),Z2682⟩,⟨⟨(R u65 Z405 65),Z3859,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u90 Z1309 90),Z2117,Z2875⟩,⟨⟨Z593,Z3949,Z593,Z593⟩,(R u90 Z1514 90),Z2313,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4039,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1693,(R u121 (R u117 Z2519 117) 121),Z3479⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3733,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1958,(R u117 Z2745 117)⟩,⟨⟨(R u90 Z463 90),Z3878,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1354,(R Z2166 u122 122),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3973,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1545,(R Z2377 u112 112),Z3327⟩,⟨⟨(R Z870 u26 26),Z4076,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1736,Z2570,Z3522⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3775,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),(R u71 Z1999 71),(R u117 Z2784 117)⟩,⟨⟨Z503,Z3905,Z503,Z503⟩,Z1421,Z2205,(R u57 Z3112 57)⟩,⟨⟨(R u70 Z677 70),Z3995,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1582 u96 96),Z2395,Z3376⟩,⟨⟨Z921,Z4121,Z921,Z921⟩,Z1798,(R Z2615 u59 59),Z3596⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z981,(R Z4154 u120 120),Z981,Z981⟩,Z1879,Z2651⟩,⟨⟨(R u1 Z370 1),Z3829,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1178 32),(R u57 Z2081 57),(R u117 Z2844 117)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3935,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1480 u89 89) u125 125),Z2276,Z3231⟩,⟨⟨(R u71 Z729 71),Z4022,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1659 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u117 Z1039 117),(R u6 Z1924 6),(R u100 Z2689 100)⟩,⟨⟨Z421,Z3863,Z421,Z421⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2141 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3957,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u90 Z1526 90),(R Z2325 u125 125),Z3291⟩,⟨⟨(R u1 Z798 1),Z4045,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1710,(R u121 (R u117 Z2531 117) 121),Z3495⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3741,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u7 Z1968 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,(R (R Z1372 u89 89) u123 123),Z2170,Z3095⟩,⟨⟨(R u6 Z638 6),Z3977,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1550,Z2382,Z3335⟩,⟨⟨(R Z894 u81 81),Z4083,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1763,Z2580,Z3545⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3783,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1130 7),(R u71 Z2004 71),(R u117 Z2788 117)⟩,⟨⟨Z510,Z3911,Z510,Z510⟩,Z1434,Z2218,(R Z3129 u53 53)⟩,⟨⟨(R u7 Z688 7),Z4001,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1589 32),Z2401,Z3384⟩,⟨⟨Z933,Z4126,Z933,Z933⟩,(R u100 Z1833 100),(R Z2619 u59 59),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3651,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z997,(R Z4162 u120 120),Z997,Z997⟩,(R u117 Z1886 117),Z2658⟩,⟨⟨(R u1 Z382 1),Z3833,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1215 u96 96) u120 120),(R u121 Z2096 121),Z2849⟩,⟨⟨Z575,Z3939,Z575,Z575⟩,(R u32 Z1485 32),(R Z2299 u46 46),(R Z3235 u64 64)⟩,⟨⟨Z739,(R Z4028 u120 120),Z739,Z739⟩,(R u65 Z1675 65),Z2488,Z3436⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3713,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u6 Z1060 6),(R u70 Z1941 70),(R u117 Z2729 117)⟩,⟨⟨(R Z442 u26 26),Z3868,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1333,Z2145,(R u57 Z2926 57)⟩,⟨⟨Z613,Z3961,Z613,Z613⟩,(R u32 Z1536 32),Z2360,Z3317⟩,⟨⟨(R u1 Z808 1),Z4066,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u100 Z1721 100),Z2553,Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R u7 Z1976 7),Z2765⟩,⟨⟨Z484,Z3886,Z484,Z484⟩,(R u90 Z1404 90),Z2188,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1571,(R u48 Z2386 48),Z3351⟩,⟨⟨Z903,Z4088,Z903,Z903⟩,(R u100 Z1775 100),(R Z2589 u122 122),Z3574⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3789,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u48 Z2025 48),Z2806⟩,⟨⟨Z519,Z3919,Z519,Z519⟩,Z1450,(R Z2222 u123 123),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4007 u120 120),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2421,Z3390⟩,⟨⟨(R Z948 u81 81),Z4131,(R Z948 u81 81),(R Z948 u81 81)⟩,(R u100 Z1839 100),Z2626,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z4138,Z954,Z954⟩,(R u100 Z1848 100),Z2643⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3818,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u57 Z2067 57),Z2815⟩,⟨⟨Z526,Z3926,Z526,Z526⟩,Z1457,(R u100 Z2258 100),Z3200⟩,⟨⟨(R u7 Z706 7),Z4012,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1644 1),(R Z2429 u112 112),Z3415⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨Z1002,Z4167,Z1002,Z1002⟩,(R Z1900 u69 69),(R u100 Z2676 100)⟩,⟨⟨(R u65 Z396 65),Z3841,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R u121 Z2106 121),Z2865⟩,⟨⟨Z580,Z3944,Z580,Z580⟩,(R Z1506 u26 26),Z2307,Z3247⟩,⟨⟨(R u48 Z752 48),Z4034,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u65 Z1684 65),(R u57 Z2503 57),Z3445⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3721,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1073 6),(R u70 Z1950 70),(R u117 Z2738 117)⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,(R (R Z1346 u28 28) u59 59),Z2156,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z625,Z3968,Z625,Z625⟩,(R u32 Z1541 32),Z2372,Z3323⟩,⟨⟨Z852,(R Z4073 u120 120),Z852,Z852⟩,(R u100 Z1730 100),(R Z2566 u58 58),Z3512⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3763,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u71 Z1993 71),Z2771⟩,⟨⟨Z496,Z3902,Z496,Z496⟩,(R u90 Z1415 90),(R Z2196 u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3988,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1578,(R u48 Z2392 48),Z3372⟩,⟨⟨Z913,Z4117,Z913,Z913⟩,Z1784,Z2607,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z977 u28 28),Z4150,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1852,Z2647⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3826,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1168 32),(R u57 Z2076 57),(R Z2830 u53 53)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z3932 u120 120),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1477 u89 89) u125 125),Z2265,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4017,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1653 1),(R Z2433 u112 112),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1027 u5 5) u53 53),(R u6 Z1915 6),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z409 65),Z3860,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u90 Z1312 90),Z2126,(R Z2880 u64 64)⟩,⟨⟨Z596,Z3950,Z596,Z596⟩,Z1516,Z2317,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4041,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1698,(R u121 Z2522 121),Z3488⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3735,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1079,(R u7 Z1962 7),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u90 Z466 90),Z3879,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1365,(R Z2167 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3974,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1546,(R Z2378 u112 112),Z3328⟩,⟨⟨(R u90 Z882 90),Z4079,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1744,Z2571,Z3524⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3776,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),(R u71 Z2000 71),(R u117 Z2785 117)⟩,⟨⟨Z504,Z3906,Z504,Z504⟩,(R Z1426 u96 96),Z2211,(R u57 Z3117 57)⟩,⟨⟨(R u70 Z679 70),Z3996,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1583 u96 96),Z2396,Z3378⟩,⟨⟨Z924,Z4122,Z924,Z924⟩,(R u100 Z1827 100),(R Z2616 u59 59),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3642,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z4155,Z986,Z986⟩,(R u117 Z1881 117),Z2652⟩,⟨⟨(R u1 Z373 1),Z3830,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1181 32),(R u57 Z2083 57),(R u117 Z2845 117)⟩,⟨⟨Z557,Z3936,Z557,Z557⟩,Z1481,Z2289,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1661,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u117 Z1045 117),(R u70 Z1935 70),(R u100 Z2693 100)⟩,⟨⟨Z425,Z3864,Z425,Z425⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2142 u46 46) u58 58),(R u57 Z2923 57)⟩,⟨⟨Z609,Z3958,Z609,Z609⟩,(R Z1531 u96 96),(R Z2326 u125 125),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z800 1),Z4046,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1715 u36 36),Z2541,Z3498⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3750,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R u7 Z1971 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,(R Z1373 u123 123),Z2181,Z3096⟩,⟨⟨(R u6 Z641 6),Z3978,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1552,(R u48 Z2383 48),Z3337⟩,⟨⟨Z898,Z4084,Z898,Z898⟩,(R Z1768 u36 36),Z2583,Z3546⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3784,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1132,Z2005,Z2796⟩,⟨⟨Z512,Z3912,Z512,Z512⟩,Z1437,(R Z2219 u123 123),Z3158⟩,⟨⟨(R u7 Z691 7),Z4002,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1590 32),Z2408,Z3385⟩,⟨⟨Z942,(R Z4128 u120 120),Z942,Z942⟩,(R u100 Z1834 100),(R Z2620 u59 59),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3661,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,(R Z4163 u120 120),Z998,Z998⟩,Z1889,Z2660⟩,⟨⟨(R u1 Z383 1),Z3835,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1229 57),(R u121 Z2098 121),Z2850⟩,⟨⟨Z576,Z3940,Z576,Z576⟩,Z1490,(R Z2301 u46 46),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4029,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u65 Z1676 65),(R u57 Z2490 57),Z3437⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3715,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1063 6),(R u70 Z1944 70),(R u117 Z2730 117)⟩,⟨⟨Z448,Z3870,Z448,Z448⟩,Z1334,Z2147,(R u57 Z2927 57)⟩,⟨⟨Z616,Z3962,Z616,Z616⟩,(R u32 Z1537 32),Z2361,Z3318⟩,⟨⟨(R u1 Z809 1),Z4067,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u100 Z1722 100),Z2560,Z3506⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3759,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),(R u7 Z1977 7),Z2766⟩,⟨⟨Z486,Z3896,Z486,Z486⟩,(R u90 Z1405 90),(R (R Z2191 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3982,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1572,(R u48 Z2387 48),Z3352⟩,⟨⟨Z905,Z4089,Z905,Z905⟩,(R u100 Z1777 100),(R Z2591 u122 122),Z3575⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3791,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R Z2034 u36 36),Z2811⟩,⟨⟨Z521,Z3920,Z521,Z521⟩,Z1451,(R u100 Z2251 100),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u7 Z700 7),(R Z4008 u120 120),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u32 Z1611 32) u64 64),Z2422,Z3401⟩,⟨⟨Z949,Z4133,Z949,Z949⟩,(R u100 Z1840 100),Z2630,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
