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
private def s2471393 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14227767301) (lf 155655) (lf 155655)) (lf 7449468967) (lf 188022797295638) (lf 136904835801273)) (node (node (lf 46731190542357) (lf 116559507521576) (lf 46731190542357) (lf 46731190542357)) (lf 34638710399003) (lf 140202699612319) (lf 3416479)) (node (lf 14832345243) (lf 175926021685296) (lf 62129454243881) (lf 3506487)) (node (lf 11745435815) (lf 5436448837) (lf 69826572574823) (lf 3375461))) (node (node (node (lf 92369178460297) (lf 14362001415) (lf 92369178460297) (lf 92369178460297)) (lf 7583703087) (lf 14564368537) (lf 1711436586065690684)) (node (node (lf 84022336846697872777953286) (lf 136351656640566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094124077) (lf 6913024067) (lf 3211535)) (node (lf 6375596055) (lf 55531042086981) (lf 136905372803301) (lf 3522881)) (node (lf 10920940892388331929608) (lf 5436465223) (lf 132507192058031) (lf 3309935))) (node (node (node (lf 253969) (lf 14227767313) (lf 253969) (lf 253969)) (lf 12349374612) (lf 14967070923) (lf 1720444884832075838)) (node (node (lf 119307280507029) (lf 131955623329876) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 129757943210180) (lf 3326231)) (node (lf 270367) (lf 127008023109831) (lf 15973843114) (lf 3342667)) (node (lf 12550791339) (lf 14966972615) (lf 62129722499121) (lf 3375481))) (node (node (node (lf 401425) (lf 17046683665) (lf 401425) (lf 401425)) (lf 104465954168982) (lf 6376054863) (lf 141304358969585)) (node (node (lf 120407194837147) (lf 139652607492186) (lf 120407194837147) (lf 120407194837147)) (lf 96114251522628260181950494) (lf 13208364209916567142438) (lf 3309863)) (node (lf 1384613) (lf 1044949476048404616) (lf 16175177933) (lf 3539287)) (node (lf 11879686315) (lf 22817710148) (lf 9445818464107209818288) (lf 3473789)))) (node (node (node (node (lf 73733) (lf 15435874309) (lf 73733) (lf 73733)) (lf 11879702695) (lf 14564384967) (lf 136904768684216)) (node (node (lf 14295441557) (lf 126455112319016) (lf 14295441557) (lf 14295441557)) (lf 94905178124558541550665770) (lf 1004422578034032798) (lf 3547567)) (node (lf 14832345237) (lf 175925887369248) (lf 66527500738601) (lf 3522875)) (node (lf 127005338443943) (lf 13758980293) (lf 69826572574767) (lf 3506533))) (node (node (node (lf 368645) (lf 16107044871) (lf 368645) (lf 368645)) (lf 91882494582086001678942224) (lf 1794139) (lf 141304224653501)) (node (node (lf 118209782161559) (lf 117660227125306) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860061) (lf 55531981545509) (lf 3326223)) (node (lf 12819112095) (lf 15369609413) (lf 136904835899561) (lf 3178821)) (node (lf 101716705222821) (lf 6375989323) (lf 16040911055) (lf 3441009))) (node (node (node (lf 647199) (lf 14630469649) (lf 647199) (lf 647199)) (lf 34638307680295) (lf 139103053766861) (lf 14093884496544365527102)) (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8523341883) (lf 1062977070777794724) (lf 3473689)) (node (lf 88521357631641) (lf 14564335815) (lf 1941613) (lf 3342673)) (node (lf 1417261) (lf 1712209) (lf 13577312605488242360368) (lf 3473785))) (node (node (node (lf 1450129) (lf 102264782405656) (lf 1450129) (lf 1450129)) (lf 12416639145) (lf 8523603999) (lf 141304291852528)) (node (node (lf 119857371906203) (lf 138553766936676) (lf 119857371906203) (lf 119857371906203)) (lf 140200551866543) (lf 128108608413863) (lf 3457321)) (node (lf 1876133) (lf 1663051) (lf 15906676909) (lf 3473755)) (node (lf 11879686309) (lf 186922681532436) (lf 1007667) (lf 3383707)))) (node (node (node (node (lf 73735) (lf 17046683653) (lf 73735) (lf 73735)) (lf 12819226795) (lf 122609976533143) (lf 8389615707)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 94905178124557991190806554) (lf 6376005665) (lf 3227913)) (node (lf 2214846491) (lf 5033746499) (lf 15638257893) (lf 3277119)) (node (lf 15503646887) (lf 14832771277) (lf 13503584177088541343790) (lf 3424615))) (node (node (node (lf 9887797121271134814212) (lf 10200743953) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3691405331) (lf 12765696389844702937114) (lf 140754468831420)) (node (node (lf 117659959230615) (lf 131953878499386) (lf 117659959230615) (lf 117659959230615)) (lf 12685107373) (lf 13134568226422340206628) (lf 3195157)) (node (lf 14966579355) (lf 1630279) (lf 16175145129) (lf 3342661)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 140203773452495) (lf 3539313))) (node (node (node (lf 1695889) (lf 15435874321) (lf 1695889) (lf 1695889)) (lf 1396149973036711958) (lf 995415378645057692) (lf 140203773386943)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 8523341871) (lf 61029808365639) (lf 3195163)) (node (lf 1368229) (lf 14564335813) (lf 68727060930637) (lf 3473749)) (node (lf 7315234859) (lf 16174948559) (lf 141303419363561) (lf 3195259))) (node (node (node (lf 3422724115) (lf 125354526933016) (lf 3422724115) (lf 3422724115)) (lf 136901614297257) (lf 69825364451407) (lf 3195139)) (node (node (lf 2214830107) (lf 138553901154406) (lf 2214830107) (lf 2214830107)) (lf 860289795624386718) (lf 127558852591782) (lf 3391789)) (node (lf 1368103) (lf 13893214411) (lf 132507057823949) (lf 3375457)) (node (lf 15906218149) (lf 14832803989) (lf 25233924200) (lf 3506559)))) (node (node (node (node (lf 1122313) (lf 11274616839) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 16711885015) (lf 8255135803)) (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (lf 104466222637210) (lf 193520355377184) (lf 3260685)) (node (lf 2080595991) (lf 1613893) (lf 132506789404841) (lf 3408193)) (node (lf 26940786663461) (lf 15906611405) (lf 16175194319) (lf 3309933))) (node (node (node (lf 1417373) (lf 12214255633) (lf 1417373) (lf 1417373)) (lf 12416491669) (lf 122610379350219) (lf 69827243663423)) (node (node (lf 1261025489527685140) (lf 117661971955796) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139100906021021) (lf 130307766132933) (lf 3162391)) (node (lf 8191210140627843104918) (lf 12027736546106338197510) (lf 16040960171) (lf 3342663)) (node (lf 11745468587) (lf 16040730831) (lf 62129856946257) (lf 3473779))) (node (node (node (lf 113261375897744) (lf 16643981329) (lf 113261375897744) (lf 113261375897744)) (lf 105015777091751) (lf 6376087639) (lf 1153061708313116862)) (node (node (lf 50031738740763) (lf 126458467762266) (lf 50031738740763) (lf 50031738740763)) (lf 69823216705583) (lf 13208364209916567371846) (lf 3195173)) (node (lf 1351717) (lf 15637979273) (lf 13429734148748914294828) (lf 3408215)) (node (lf 4094009381) (lf 1794261) (lf 141303419314385) (lf 3375485))) (node (node (node (lf 10109040946669330530323) (lf 138548666662936) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16711622809) (lf 122610245099727) (lf 3285391)) (node (node (lf 4093911069) (lf 139654083887216) (lf 4093911069) (lf 4093911069)) (lf 1144019320927797406) (lf 62129454243941) (lf 3359031)) (node (lf 56628540203047) (lf 1679437) (lf 139104127590605) (lf 3490145)) (node (lf 3288719399) (lf 990910679573102740) (lf 25233924200) (lf 10200743941))))) (node (node (node (node (node (lf 548871) (lf 14362001413) (lf 548871) (lf 548871)) (lf 7449600047) (lf 188022327394326) (lf 140754200363224)) (node (node (lf 10182728842672787832836) (lf 117659019165736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 33539064487963) (lf 140202699579599) (lf 3449251)) (node (lf 10805813397) (lf 175926021685280) (lf 66527500754985) (lf 3522871)) (node (lf 12282306727) (lf 7315529805) (lf 62129856897103) (lf 3391845))) (node (node (node (lf 237585) (lf 14630469639) (lf 237585) (lf 237585)) (lf 3288703017) (lf 136903762026649) (lf 208915598884924)) (node (node (lf 84023517438318590189256710) (lf 138550679928886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094124061) (lf 1594330349893869634) (lf 3244303)) (node (lf 6375858207) (lf 11953868503918561476612) (lf 16175145189) (lf 3547567)) (node (lf 10920940892388331913224) (lf 6376005711) (lf 140203907735759) (lf 3342703))) (node (node (node (lf 385041) (lf 14228267092) (lf 385041) (lf 385041)) (lf 12617810068) (lf 14698504347) (lf 1720444884831944766)) (node (node (lf 119307280490633) (lf 136353669906516) (lf 119307280490633) (lf 119307280490633)) (lf 4228341815) (lf 129757943210148) (lf 3375385)) (node (lf 2214830105) (lf 126458200178887) (lf 130857723052202) (lf 3178833)) (node (lf 1433771) (lf 16040714439) (lf 13577312605488510992464) (lf 3408249))) (node (node (node (lf 663569) (lf 17046839422) (lf 663569) (lf 663569)) (lf 101167352037526) (lf 8523604055) (lf 141304224751857)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309487) (lf 13208364209366475784230) (lf 3375401)) (node (lf 15369314469) (lf 1044953874094915720) (lf 16175177901) (lf 3359067)) (node (lf 11611234469) (lf 22817710100) (lf 9445818464106941382832) (lf 3506557)))) (node (node (node (node (lf 172037) (lf 16107044869) (lf 172037) (lf 172037)) (lf 12819243183) (lf 14564384919) (lf 1153058409375531192)) (node (node (lf 14295474325) (lf 131952670539816) (lf 14295474325) (lf 14295474325)) (lf 94905178124558541550665754) (lf 1144036915530088606) (lf 3383707)) (node (lf 14832607389) (lf 4765294659) (lf 66528037642281) (lf 3178813)) (node (lf 127005875314855) (lf 14832738507) (lf 69826438291535) (lf 3539301))) (node (node (node (lf 368669) (lf 16643981319) (lf 368669) (lf 368669)) (lf 797232803100295312) (lf 1558312547588464714) (lf 141304224522429)) (node (node (lf 118209782210711) (lf 119859250413626) (lf 118209782210711) (lf 118209782210711)) (lf 8389107757) (lf 59930430971973) (lf 3358995)) (node (lf 14966595743) (lf 15369674949) (lf 15638241449) (lf 3195205)) (node (lf 6789194545579406164104) (lf 7449731147) (lf 16040911023) (lf 3457393))) (node (node (node (lf 9961593105864873607174) (lf 14630920282) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638307680279) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 7969822186296669536392) (lf 125358687682646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228309039) (lf 1892455) (lf 3490073)) (node (lf 88521290514576) (lf 15638143175) (lf 68727060930661) (lf 3375445)) (node (lf 3288703019) (lf 7583965263) (lf 13577312604388730732592) (lf 3506553))) (node (node (node (lf 1712273) (lf 116558433779736) (lf 1712273) (lf 1712273)) (lf 12416639129) (lf 52232909938767) (lf 141304157634800)) (node (node (lf 119859250954395) (lf 139653278580836) (lf 119859250954395) (lf 119859250954395)) (lf 140200551866527) (lf 130857454854342) (lf 3522857)) (node (lf 11611218085) (lf 50033081294923) (lf 16980484301) (lf 3490139)) (node (lf 12685025453) (lf 14564368581) (lf 811059) (lf 3408255)))) (node (node (node (node (lf 188423) (lf 139271) (lf 188423) (lf 188423)) (lf 16040452267) (lf 999917878962077846) (lf 8389615675)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 105016045559979) (lf 23623090256) (lf 3178765)) (node (lf 2214846487) (lf 6644359235) (lf 128108608659625) (lf 3309887)) (node (lf 127005875364007) (lf 15906513101) (lf 13503584176538181550126) (lf 3457383))) (node (node (node (lf 1286289) (lf 10201735192) (lf 1286289) (lf 1286289)) (lf 3959840787) (lf 1558312547386998810) (lf 140754468700348)) (node (node (lf 117659959279767) (lf 136351925076026) (lf 117659959279767) (lf 117659959279767)) (lf 12685107357) (lf 13134550210374361710628) (lf 3227925)) (node (lf 12819095703) (lf 56630687883331) (lf 16712016041) (lf 3162439)) (node (lf 1400875) (lf 14027448523) (lf 140203773452463) (lf 3359091))) (node (node (node (lf 1433759) (lf 15436226662) (lf 1433759) (lf 1433759)) (lf 1396146124410372118) (lf 1135028616763637916) (lf 140754603065566)) (node (node (lf 32437539397651) (lf 138552827412566) (lf 32437539397651) (lf 32437539397651)) (lf 8523341855) (lf 61029808365607) (lf 3244315)) (node (lf 1400997) (lf 15638077637) (lf 68727060930605) (lf 3490133)) (node (lf 3288703013) (lf 16174948557) (lf 141303419347177) (lf 3219847))) (node (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 136901614297241) (lf 69825364451359) (lf 3219847)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 1144019321196298414) (lf 1071984270166769830) (lf 3457327)) (node (lf 30239724216359) (lf 14698520779) (lf 132507057823917) (lf 3408225)) (node (lf 15906349229) (lf 14295802005) (lf 25233924200) (lf 3539327)))) (node (node (node (node (lf 9739988966106397196292) (lf 12214255623) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1450033) (lf 14564384921) (lf 13946306041455445753914)) (node (node (lf 30238650327059) (lf 125356540198966) (lf 30238650327059) (lf 30238650327059)) (lf 103366643761306) (lf 23622975520) (lf 3293453)) (node (lf 4228112411) (lf 46734412128323) (lf 16712016103) (lf 3440961)) (node (lf 22542605918217) (lf 8707854109071898132676) (lf 16175194287) (lf 3342701))) (node (node (node (lf 1679517) (lf 12215001142) (lf 1679517) (lf 1679517)) (lf 12684927125) (lf 14832853195) (lf 69827243532351)) (node (node (lf 1261021641035644936) (lf 119860995244116) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16980091053) (lf 130307766132901) (lf 3211543)) (node (lf 1318945) (lf 14430101703) (lf 15906463915) (lf 3162443)) (node (lf 12550774955) (lf 13893198023) (lf 62129856946225) (lf 3506547))) (node (node (node (lf 1187857) (lf 16644186232) (lf 1187857) (lf 1187857)) (lf 105015777091735) (lf 6376087631) (lf 140203706269886)) (node (node (lf 50031738707987) (lf 131956025983066) (lf 50031738707987) (lf 50031738707987)) (lf 69823216705567) (lf 13208364209916567371814) (lf 3227941)) (node (lf 55528357437477) (lf 15638077577) (lf 13429788193594314162220) (lf 3424599)) (node (lf 7315234853) (lf 1794263) (lf 9445818464107210014928) (lf 3391869))) (node (node (node (lf 1220629) (lf 139648178307096) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 140202699612375) (lf 3293443)) (node (node (lf 4093878293) (lf 138555109113976) (lf 4093878293) (lf 4093878293)) (lf 4228358193) (lf 66527500755045) (lf 3408183)) (node (lf 10846928735012546469894) (lf 5436448843) (lf 139104127590573) (lf 3514795)) (node (lf 4228259887) (lf 1761367) (lf 141303956185305) (lf 11274616837))))) (node (node (node (node (node (lf 548883) (lf 14630469637) (lf 548883) (lf 548883)) (lf 91277957943850287122169894) (lf 1540282755446259734) (lf 140754200363192)) (node (node (lf 10537345173) (lf 119858042454056) (lf 10537345173) (lf 10537345173)) (lf 67624059232299) (lf 140202699579551) (lf 3482023)) (node (lf 12684894365) (lf 1441185969645944864) (lf 66528037642341) (lf 3391803)) (node (lf 15503532199) (lf 7315497029) (lf 62129856897071) (lf 3424613))) (node (node (node (lf 368657) (lf 15301640199) (lf 368657) (lf 368657)) (lf 7583703085) (lf 16711884953) (lf 208915598770236)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 8389107771) (lf 1876069) (lf 3260687)) (node (lf 10805829787) (lf 11953940561512599404548) (lf 132506789388457) (lf 3391811)) (node (lf 101716168335525) (lf 7449747535) (lf 140203907735727) (lf 3375473))) (node (node (node (lf 647185) (lf 14362001425) (lf 647185) (lf 647185)) (lf 103366442385556) (lf 999920078253801626) (lf 14093884496544365527102)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228341807) (lf 127558718357668) (lf 3408153)) (node (lf 270365) (lf 14564253893) (lf 15839346858) (lf 3211601)) (node (lf 12550791339) (lf 16040845519) (lf 13577312605488510992432) (lf 3424633))) (node (node (node (lf 1187977) (lf 92369177608216) (lf 1187977) (lf 1187977)) (lf 855785096552431766) (lf 6376054815) (lf 141304291885304)) (node (node (lf 120409073901723) (lf 131956697071716) (lf 120409073901723) (lf 120409073901723)) (lf 105015911309471) (lf 131407277777095) (lf 3408169)) (node (lf 1417381) (lf 1044953874766020744) (lf 16980484325) (lf 3391835)) (node (lf 12684992683) (lf 186922681532436) (lf 9445818463007429755056) (lf 3539325)))) (node (node (node (node (lf 303109) (lf 16643981317) (lf 303109) (lf 303109)) (lf 16040468655) (lf 14967038151) (lf 1153058409375531192)) (node (node (lf 116558702772373) (lf 136350717116456) (lf 116558702772373) (lf 116558702772373)) (lf 94905178124558541550600218) (lf 1144036915530023070) (lf 3178761)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 132506789404901) (lf 3195197)) (node (lf 12282355879) (lf 15906480331) (lf 69826438291503) (lf 3359079))) (node (node (node (lf 630813) (lf 16912449543) (lf 630813) (lf 630813)) (lf 1080961229026328720) (lf 1558297154224209946) (lf 139104127525053)) (node (node (lf 100066162573463) (lf 125356808634426) (lf 100066162573463) (lf 100066162573463)) (lf 8389107741) (lf 59930162274341) (lf 3522835)) (node (lf 10671579287) (lf 125908377247941) (lf 16712081641) (lf 3227973)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 17114718415) (lf 3482023))) (node (node (node (lf 1302673) (lf 15301640209) (lf 1302673) (lf 1302673)) (lf 30239992635415) (lf 139103053717709) (lf 141304358887615)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228309023) (lf 61029942616163) (lf 3522841)) (node (lf 88521290481808) (lf 14564253833) (lf 62129722662989) (lf 3391829)) (node (lf 3020251173) (lf 7583965261) (lf 132507192107241) (lf 3539321))) (node (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 16711622839) (lf 69825364451415) (lf 3162371)) (node (node (lf 119859250970779) (lf 131956831289446) (lf 119859250970779) (lf 119859250970779)) (lf 140200551833775) (lf 130857454854310) (lf 3260715)) (node (lf 15369314469) (lf 1486230763086635074) (lf 16980484269) (lf 3539291)) (node (lf 15906250925) (lf 14564368533) (lf 203417839222834) (lf 3441023)))) (node (node (node (node (lf 319495) (lf 1187847) (lf 319495) (lf 319495)) (lf 12819226791) (lf 14564384981) (lf 8523833435)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (lf 105015911211163) (lf 23623090208) (lf 3195149)) (node (lf 4228128799) (lf 6644392003) (lf 136905372803303) (lf 3350935)) (node (lf 1035927981531660455) (lf 14832738501) (lf 16175194343) (lf 3506535))) (node (node (node (lf 1417361) (lf 11274616849) (lf 1417361) (lf 1417361)) (lf 12685090981) (lf 12765696389844702937114) (lf 139104060407996)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 16980091067) (lf 13134568224772871192612) (lf 3277077)) (node (lf 14966579351) (lf 56630687948871) (lf 9150666052579048063144) (lf 3211591)) (node (lf 32438747504683) (lf 14027448519) (lf 9372026984762097385646) (lf 3391859))) (node (node (node (lf 1695903) (lf 16107044881) (lf 1695903) (lf 1695903)) (lf 1396149973036613654) (lf 1135028616360984732) (lf 140754603065534)) (node (node (lf 50031738724379) (lf 139652339056726) (lf 50031738724379) (lf 50031738724379)) (lf 34638576148527) (lf 56631493189671) (lf 3277083)) (node (lf 1400999) (lf 15638143173) (lf 68726792429645) (lf 3539285)) (node (lf 4094042157) (lf 1080978823360118928) (lf 132507057856721) (lf 3277179))) (node (node (node (lf 3422740499) (lf 131951596797976) (lf 3422740499) (lf 3422740499)) (lf 12416524441) (lf 69825364418639) (lf 3227907)) (node (node (lf 4093878299) (lf 136355548954736) (lf 4093878299) (lf 4093878299)) (lf 1144019321196298398) (lf 130857387475110) (lf 3178801)) (node (lf 56628003282983) (lf 14698537163) (lf 139104396091597) (lf 3440993)) (node (lf 1433647) (lf 121510599237829) (lf 3080313) (lf 57349)))) (node (node (node (node (lf 9740061023700435124228) (lf 12482723847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719405) (lf 136903762043033) (lf 2072701)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 104466155389082) (lf 6913040483) (lf 3326221)) (node (lf 6375596059) (lf 55530505150531) (lf 136904835915945) (lf 3473729)) (node (lf 10920940892388331929636) (lf 1695823) (lf 140203907735783) (lf 3162479))) (node (node (node (lf 1679533) (lf 12482723857) (lf 1679533) (lf 1679533)) (lf 12617973924) (lf 14832853147) (lf 69826438225983)) (node (node (lf 1261025489527685128) (lf 125358553464916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16980091037) (lf 128108474179749) (lf 3227927)) (node (lf 2214846489) (lf 15503843527) (lf 16040681643) (lf 3195211)) (node (lf 1417387) (lf 14966972619) (lf 62129856716849) (lf 3539315))) (node (node (node (lf 139273) (lf 16912449553) (lf 139273) (lf 139273)) (lf 101717107859607) (lf 8523604059) (lf 141304359002361)) (node (node (lf 10404224882845128286226) (lf 136354072559706) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216672815) (lf 108202919607636519910162470) (lf 3309861)) (node (lf 1315075283132653572) (lf 1044953874766020804) (lf 16175177957) (lf 3473751)) (node (lf 7315365933) (lf 14631485652) (lf 9445818464107210014896) (lf 3416479))) (node (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (lf 1116994424628641944) (lf 122610245099679) (lf 3326211)) (node (node (lf 10537361557) (lf 139654620758136) (lf 10537361557) (lf 10537361557)) (lf 4228358177) (lf 57731273498665) (lf 3424567)) (node (lf 10847144907794660253702) (lf 5167996997) (lf 9298240007367613317292) (lf 3539297)) (node (lf 7449485359) (lf 52232641372183) (lf 141303956185273) (lf 12214255621))))) (node (node (node (node (node (lf 1161964988953313284) (lf 15301640197) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 11879702699) (lf 1540282755446259734) (lf 140754200232120)) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 94902964506261946789871642) (lf 1144036915530088654) (lf 3514795)) (node (lf 12684861589) (lf 175926021586976) (lf 62129454227497) (lf 3440955)) (node (lf 100617059377319) (lf 14027432139) (lf 69826572574799) (lf 3457381))) (node (node (node (lf 630801) (lf 15435874311) (lf 630801) (lf 630801)) (lf 7583703081) (lf 1117012018962530456) (lf 141304224653533)) (node (node (lf 118208171548823) (lf 116560715481146) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860077) (lf 59930162520133) (lf 3293455)) (node (lf 10805829783) (lf 14295867589) (lf 16712016101) (lf 3490115)) (node (lf 128105521160359) (lf 5302214727) (lf 17114718439) (lf 3408241))) (node (node (node (lf 647175) (lf 14362484822) (lf 647175) (lf 647175)) (lf 1499191) (lf 139103053766869) (lf 1720444884026638398)) (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341791) (lf 129757741613220) (lf 3424537)) (node (lf 270361) (lf 15637995717) (lf 15973564586) (lf 3260753)) (node (lf 1532075) (lf 8781650092566125297862) (lf 13577312605488510795824) (lf 3449251))) (node (node (node (lf 1319057) (lf 100065759117336) (lf 1319057) (lf 1319057)) (lf 104465886920854) (lf 8523604047) (lf 141304291885296)) (node (node (lf 102265185861787) (lf 136354743648356) (lf 102265185861787) (lf 102265185861787)) (lf 140200551866551) (lf 131407277777063) (lf 3424553)) (node (lf 15369347237) (lf 1044953874766004360) (lf 15906676941) (lf 3440987)) (node (lf 15906218155) (lf 186922681532436) (lf 1007715) (lf 3359103)))) (node (node (node (node (lf 565253) (lf 16912449541) (lf 565253) (lf 565253)) (lf 11745452199) (lf 14430036119) (lf 8523849851)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 94905178115550791936065562) (lf 1144036915261587614) (lf 3211529)) (node (lf 1302559) (lf 6644342851) (lf 136904835916005) (lf 3277117)) (node (lf 15503581351) (lf 14027432133) (lf 13503521126143398363182) (lf 3408231))) (node (node (node (lf 630829) (lf 17046683655) (lf 630829) (lf 630829)) (lf 3959873587) (lf 1558312547588464666) (lf 140754468831452)) (node (node (lf 117658348617879) (lf 126456320278586) (lf 117658348617879) (lf 117658348617879)) (lf 11658900734477227884572) (lf 13134568226422340206660) (lf 3178773)) (node (lf 12819095707) (lf 125358554316997) (lf 136905372803241) (lf 3293509)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 17114718383) (lf 3506545))) (node (node (node (lf 1433745) (lf 15302008932) (lf 1433745) (lf 1433745)) (lf 1396149973036711974) (lf 139103053717661) (lf 141304358756543)) (node (node (lf 7969822190145161560200) (lf 131955757547606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523341879) (lf 61029942616135) (lf 3162395)) (node (lf 88521156264080) (lf 15637995657) (lf 62129722662957) (lf 3424597)) (node (lf 4094009387) (lf 12396716465226540220432) (lf 141303419363565) (lf 3187075))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 101717107875993) (lf 52232909938719) (lf 3187075)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 140200551833759) (lf 1071984270166769830) (lf 3309867)) (node (lf 15369347237) (lf 1486237360290627659) (lf 139104396091621) (lf 3318163)) (node (lf 12684992677) (lf 14832804037) (lf 2039929) (lf 3473791)))) (node (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (lf 16040452263) (lf 136903762043093) (lf 8523833403)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 104466222637226) (lf 193520355377184) (lf 3244301)) (node (lf 6375612447) (lf 11880144576919061954627) (lf 16175145191) (lf 3375425)) (node (lf 1384489) (lf 15906480325) (lf 17114734831) (lf 3539303))) (node (node (node (lf 1679505) (lf 11275477032) (lf 1679505) (lf 1679505)) (lf 12685090965) (lf 14967087323) (lf 2089087)) (node (node (lf 18143619768341) (lf 139650460008506) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021037) (lf 13134568226422339960868) (lf 3326229)) (node (lf 14966841503) (lf 12027664488512300269574) (lf 16040960203) (lf 3227975)) (node (lf 163830319906859) (lf 14966989007) (lf 1974385) (lf 3424627))) (node (node (node (lf 1695919) (lf 16107315312) (lf 1695919) (lf 1695919)) (lf 11437260579116744491030) (lf 1826911) (lf 140754602934462)) (node (node (lf 50029859659795) (lf 125358956118106) (lf 50029859659795) (lf 50029859659795)) (lf 69823216705591) (lf 61029808136231) (lf 3178789)) (node (lf 11409866916) (lf 14564237449) (lf 68726792429613) (lf 3359063)) (node (lf 7315267629) (lf 1761493) (lf 141303419347153) (lf 3309947))) (node (node (node (lf 3422773267) (lf 136349643374616) (lf 3422773267) (lf 3422773267)) (lf 16711622825) (lf 69825364418591) (lf 3260675)) (node (node (lf 2214830101) (lf 138554572243056) (lf 2214830101) (lf 2214830101)) (lf 1144019321196232862) (lf 1908841) (lf 3309873)) (node (lf 56628540153895) (lf 119860593524939) (lf 139104396091565) (lf 3473761)) (node (lf 3288719403) (lf 121510330671253) (lf 25233924200) (lf 1187845)))) (node (node (node (node (lf 11342651529) (lf 14227767303) (lf 11342651529) (lf 11342651529)) (lf 3288719401) (lf 16711885013) (lf 208915598884972)) (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 6778806339) (lf 3162383)) (node (lf 4228112407) (lf 55531042021443) (lf 15638257833) (lf 3506497)) (node (lf 10920940888539839889416) (lf 5436465227) (lf 132507192058063) (lf 3285391))) (node (node (node (lf 112161730035856) (lf 12483436602) (lf 112161730035856) (lf 112161730035856)) (lf 12617973908) (lf 121510733373595) (lf 1720444884832075870)) (node (node (lf 1261025489527668744) (lf 126458065109076) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1135011022429847708) (lf 130307497435301) (lf 3277079)) (node (lf 2214846489) (lf 15503909063) (lf 15973843146) (lf 3244363)) (node (lf 12550774955) (lf 16040714443) (lf 62129722695761) (lf 3252619))) (node (node (node (lf 270353) (lf 16912621692) (lf 270353) (lf 270353)) (lf 104465954168998) (lf 6376087583) (lf 141304359002353)) (node (node (lf 10404368998033204142098) (lf 138553095848026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216672799) (lf 13208337187768711561254) (lf 3227943)) (node (lf 1315106069726666756) (lf 972891882010476680) (lf 16980517101) (lf 3490135)) (node (lf 90673421238059478307651620) (lf 1744981) (lf 8892402629997261095088) (lf 3441021))) (node (node (node (lf 46731190509587) (lf 102265856147496) (lf 46731190509587) (lf 46731190509587)) (lf 1531963) (lf 140202699612367) (lf 3350935)) (node (node (lf 12684861595) (lf 139654889193596) (lf 12684861595) (lf 12684861595)) (lf 4094042145) (lf 66528037642343) (lf 3473719)) (node (lf 10847144912193109417990) (lf 7315497035) (lf 1957999) (lf 3309923)) (node (lf 4228243495) (lf 188022797295686) (lf 141303956054201) (lf 12482723845))))))
set_option maxRecDepth 524288 in
private def p2471393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a5a54cc51709d92a5e54887fb13ca023c0068009152e17cc3fe87c90d0a2a641314a6f93ca2a443fd86830ff20034004826b0ffa29d44008a6b0bee1f043e4868b0d0a1f9c374819f034605dc11388091016145c4e084b58b3a29bc25a881094d713dc5354a998dd205c40cf4a9793ca2a443fd800d001205dc4bf4a958c2a190a549c61514a92a4634187f9152610845484a938d061fe4047801f04ea032c0448a91900229d44f24a8f8306098a546c7ed151727ec2f84a898b3e13aa543c54909812a160b884f4950706441314a8188b2125253fc33109e929f62ce84ec94f713b41618171049d29e616b8a2894ef07f4183497992f21f0a53ac5f51392268c3e147538ea629ce2f986870f9529c60f7803e94df15fc2ce8811059e19024e0ca69100e14244e08a6d82e213b2535c509100e29a619581690989299e2128a6584f2181a531c2790c09298630f8a5f93361f6252ec41d0c11296e27b85270a3627a252cc59712b5295e2318a5493cb27944064a55859e190a529c97307fd29463e3875a927324e41ff4a498fd21d5a4f2c6830ff209e44f28a45884a181a4f2c08f148a17ec4f24a458d061fe4516c279141f109430449e593ea146c4f287fb101205c40bb896b0ff9279627b85270a36283c4f249e993d22022507c809148a201a4f4c98b100d12d62f386170c1e18543ff880f100a003c00682b50bea1f0c340874d0f06272440084470c6a15242b284b5100d1c46352879f0e211c363e9870c8d97157c31746c982da1494362c55d09851aa61d18a0e8d071a0c406800b001217d43e586870d96292233fc04b0cfe1aa2341c08f0d8a026451687fd0d9227744f4880f0cc61974405881113ba0b040058009028e118c05f86c30d8e1a2c34187e70e361dd43238a4d860e16f424c4a2d811e1b1404c87fd149a1b260a3800b001202fc36486850dd228b2527c459085d29363fe81470012002c05f86c70d061c6c361868b0fce277416083031452204432e82e7101e0a943ff497b8e9a1f743b946c59006003c0058009028e02fc4bd86c4949709b430449798d0225e2524c147017d291e15a8634948b289c4c546eb8d121baa521c55d0bbd29062c5863e8dcf1f1c3734a3f826e085417b4a3d88ce191a4c5c00f001a262a51dc32b098128262ba8a08947324443a74a378b0228d624e84d89467127426f4a31893a160427c84da945f062c2764a2d92d609b40b889e50c0928ae17382989453118c3214a2794161b92512c483144716c43294a21867e13aa50fc18b135528764cd87709437085402c4a198d061dd250bc45d0929285628a8602942709b43034a118d961a1c3e585f4941f0e9431f49e5801a002427b853313c928364fc863e94171f743c14a098aee00fa503c77b0d95267e4848581133d28164fb85f2940714b43014a01865613124ffc6f913fb1fa438b49fb8d061f124fcc99d12111b3e3e786ce93ef1f143e3871a93eb14cc4d049f38c860ec432046d18fa61b424f8c54b13df13e44b249ed8bea267432149eb87fe0ebc31f49e98c26183c3ff82e71021279e15a829893cb067c3fd49e382da14ac26149e18b5a194a4efc7c91296136a4eec26d04c1276e152862293b31a1437449d78af600fa4eac59d0ca9274e2fb89d18c46273e3e189cd8fba1f6a4e5c4170c0d2726007800b07c9271e20c8602938b1a043c749c388ba190a4e0c00d001225fe4bf819e9313262437449bf93761be24dec57f09d926ee34589b98f8217d24dbc5970ca526d61f289b38e9a26c634089af8f8617d24d6c99d0be926ae134826293531a1c3a949a787ca26963c387ad0ea1268e3ee874c934309dc304499f8c8226763e0899b8fd21f9a4c9c49d132526662a58806932f13644cac9690f81264e007800d132312cc4c7c94f0bed26363e287c70f5119e633c80de9317127425949898f5a1f2236fc7bf0dbd261e2ca84ec930b1a2c3e085f692ff25fc374498386560d9a4c0c50f0c0525fe34287c90bed25f62b2863092f70f5c340880112f31d341f24977883e180a4bac33507fe0ec426c49738eb61f1c3f64971867e13c24b7c6a30e6f1efc39b496d88d60cd41ff46ed8b3a178a33cc6d50cf21bb40db496b84da098a4b4c7e90f19259e1ca803e92cb127425849638216114c1c583990a8925561c589548ae7131426183970ae600fa4aec3c312b925860e3854692bf16542a3495d843201624adc6610ca525660ce878d0fd21b8a4abc26704be09cc0574955871a18ba4a9c5a312a3197c329494f8f061f743e1494d813e027448c494b8f5a1e4a4a4c07b07c5251e17584850cb5251618f84ae92871a143c349418132094249fc177049d24e649c8756927b0e6429f493b8b2e195249cc68b0e9524de3ab83fe926b112401f493385722472498c5410a8e07cc1c6803e925f08540ab492d82e205640ab492b8d4219ce01886730d2919b633680069253001c018866d0f9e1a4a493c24f124b1f04491c7e90df1248628284b0923f1a7c3e78742923b15b42b5803e92370b5c320491982f2245e003804b0ce21f4c35049158d42012a489c61f12231a0c3ef490f8f661fa43e0490d830a13c2485c5050be5242627f85f0920f0224120490582da1312481c8bf09fe2302480c90111ce23bc27c88f49203240447184ff11c9240627d850511d9) (q (ReplayFast.packedGroup 6 0x2ce43e387a915e12ce63c88a13166e20ea58fcbbd0e391c86229884b08ba18545a18bbb109e0fd4390885715e62854429849d0c7e1fb43f387c70fd21e443b88b29163e20ec59c8606963f13dc2978b1e967309cc59c4af380d601a457947219096117430a8b4b053e1c8441d82cf14aa1f9c3f487170c0e2f6e1818301028e089c419827b106d1c86303827304e220cc41b8147044e0c2439087230efa12525a5c84b08ba185442786310a922f14035806517b2214c27c85811696190c19887ef0f5a1eac2e28227106e14cc1b24bd98a36180a5a1cb4317af0f5c4234b4b89f228dc59786429687114c425865d10c6117430a866310ae18ac1fa8bd70fda1fac3f387c70fba1fa43ad87650e2e10bc0688b43178601ac033806506be0d941fb8533106e089c18385fd019e2d2a5ebc84b0c2a2f145144453806600dc2294bd580d601a42a485950bbd2eee01980371776114a5e9c7c70f8a17d25e8c2c104bd2f3e4ed8bcd95161f7a4c1c52713052f2e2c08856979313dc4c14b4385820b245a14bc786321d4a5e2c2c1009a00cc164883f01d20a624c1c06b00ca260a5e1c33107fd2f063f785c9177b1eb43d54b1f963e136a5ddc5651776214c5de8bbf8a2213025dec03700660cac2284bbb806600dc22884cb07ea01ac032832b06be01441eb83429773148c51d4bb786320f825dac2c90c811d4e3a983e09767026457e82cf164609425d8c2b512f92a6e03d826d15352ebe2f5824e975b09444a6824e8d471a8c0254997932e17c239dc7cf0e760db25d5c5a70ca50fd64258033006e114421083f495e715fc57943f587ea107c42d4ba98b2a2d12582c56f15b90fd641983f5082a211c22c8b050f8e2e825d3c147093526de32f89b6974b1f143e38775174711645854ba18eea2c2a582c06b00ca1d6c3e283ff06622c141b04b9f86220db25ceca1d09292e6e4c286f89433051c50c849497331dec3bc4b5f811e0cc45af4b97806e00cc229803700660f6422a4b9582da09f24e7c9cf0c492e4e0e3829c9723165c3354b8f883e29925c6c5270c052d7e5af80c696b7023c200443796b610dc028804d07b212224edc61313b52e0e035806917052e2e1738654971329243b84b878bd2093a4d8c9b10fb52e162a485970bc11a0634087db0c3d2e0e2cb85e29227242c2a58912958712745614b8192d21f625bfc7e716fb1fa43d24b7b94be188a5bcc5f510b52dde30f8a5f0c7d2dd633285e096e7244c2f94a0d8b0228325b8ca8d0c7d2dbe1368b6d8c12181c296866696d71bac0d14b69892a2d9e3118b65939a1dca5b1c06700ca02a45b0c27301992d7e1fb835e96bb16e42494b5b87ae10da5acc089018d2d5e160824e96ab14cc41b4b53858217142bf865496a3197c57a4b4f85fa12525a6c08904f92d2e0a38832969310745324b4780d601a42f186270bbd2d1603580690cc614542f14b43853220fa4b7c33712de012a50cca190be12d060358065167f0cfc28d841906c92cf620c8608967709e459ccb0b10652cde27b85270a66213c41b849d166b05dc26d49c582ee17b426d89c50f692cce1278b318fda1bf63e386fc965f1fb4596c7c70f212cae3f889a907c12ca603580690abe1792593c9b307c52a8e55185f68d171a2c3f38a54964b01ec1f34b238ebe1dec3804b218eb21f743da4b1f82ee20da580c29f16012c76035806500a200dc1a1832f06c12c6e0a385f5092a286650c87c496330a7c311493992720f8a58bc177162b089c0d04b1386620d7a588c099028e1004587c7570d161dc424a4b0d8ee62c2e0a38494961310044ddc9bb0ead2c1e2d38654960b13dc2fb4437806e00cc21b8450960729243e046878ebe0264161822f0d0e1c041284b0180f608fa57fc26d10752bf604c840095f701340574a7394e61d7a57cc68b0eae100257bc04f009a0ad450982f095eb01ac034859715e7157c2f04af1844e1712577c06900ca09c453a4aed86620d82575c57f0ca52ba614f863495cf09dc3024ae5931e12c2487c5ed121e17da571c19109e92b860c884f095bf0b244e14add8cbe18c256dc2c915b3051c1814ad78cbe18ba56ac3030d131a243904ad388c618fa568c147017124464888784959f09b411e4acd89f617c2565c06900ca062c0d54ac989b6214a563c099158b0b0c1284ac382ee137a560c5150cc6181255fc6f90fd21b0a55ec8150fee016c03e808112512aee14f823c95730b3c12a46718fa619c255bc14706112ad60a2892b9256012a559c33108052ac604c8402955f07640e98308955b0c64265806b00ca014420c853306860d82555c141059a0c1a554c27703612a9e4a6883a8ddb01ac034865f0dd92a9628f84ea8d271a4c01849a788f6211a489c9130f8919be4d384ae8cdb19bc3364aa38f9626a41f14aa18096163c353876f0f4119161648644953f1f3c39d4a9787120cba12ec15104ba0902548c6330c62113c5044a89893a16544774a75831606ba537c393071e1302535c95506ed27061a08a88926b0e5419746e9889624d2342c33d09d512d62ca84ea81932a443fd89e50d061fe404787f7001a00245378a97101229d44008421011229ac06485f70f821f2434586850fce1ba40d182271016145c4e085a10b3e12d402c87fd02520982535ca6b13c92a760448a9b82d2090254bc9e50a06) (ReplayFast.packedGroup 6 0x41c04649ef8abe2b724abc22f126f0b0c12747e78a5e2b9a3dac7b50bd91f160b184c28f3b19843c247878b4a0ba432a47858832280a3c1c2ef090a195a34fc7cf0d3d1de620f88dc8eb717b459083fe8e9b19ac32946c787ea2e5a34ac9b10c3d10de3e7879c87eb066c42d884f0d2a214c1fa84f70a0a2d1c42b43f5886e066c42d83f510a62d7c223884307f601ac03285f10ea61b1c3e187c50f820c6441984270fba1f1c3f4835f06ce1d3438d87570662139428f851707c6100c1ff883710ae02dc23188630cb60b045d246c790a62d7c1fa84471086066c42d85f10ea61f0c3e287c1063e1f743e387e90e9a1dd43ab83e30eb6118c36388628eb702d440a87f707fe1004249849500da0e8407b83390eb61cd2363c3f5086e169c3298627087614fa34acb5f07ea111c42183fb0336216c427881500b61fdc27d849d0d8e109c05a8695159a1d4c3e187c90f820c7c3ee87ad0fd21d343c9875707c613644ba84df08060ffc100894d00da1194350c04b01421a943cf86be8d2b066c42d884f09f629cc5af833107ea111c0cd83fb10b61b1c213884f09f6210c0358065159a1d4c3e1831906421f741b0874d07c61de44318b5116be066c1fa844707f6210c21b885b0d8e109c198884f09f61d4c190806500d60c641b08acd0f861f743a683e30ef2218c3e487ad0f260cd424e84cb10ae14d43c2840108ca1a5426d817100d2019413a816103551a5656687c50f8e1dd438d87c90f5a1eac3e187dd0f0613ec40a805b0fee15fc2c2804b0d421f4c34a8787093616e42de89650fce00c407d83088fcf076418282c10cb51e1e02d87f709220514018854f044a172a3c2c07b00ce0194047827501891de603d885b109e2b343e287c70eea1f243d6879306660cd405a849d09f6132c40a806700ca016c3fb84630802124c24a808f00da0514062877910ae14d42c0826f154e136a3bcc05b0fee16dc1e787450eb71f4c35880828e9f0f844d284b28d8f213c42184fb09960fec035806500a21d4c18c834306bd10f63f48b13126d066e594885712ae214c21e884f09f212740cd8b5f07ea2e5c2238437006e1b1c43184630b022f741978b128d8f215c429865d0cae2fac57b443d83362d7c4ab83fb00d601940288be883372e5c21e865d086e195c160895710a62ca442b8beb03361e3c3c687910fba1fa43e387830f4a1c5c363875a83372ca442b8b97087a197421b86570582255c4298beb03361d343a787510fba1f1c3d687190f4e1b1c3c3875b909e127427c842510662b6414f86310a9212bc2e28227155a20da0cdcb2910ae0fd45cb843d0cba10dc32b82c112ae214c5f58b5f088e210c3f387c70f0a1d6c0cd842510662bf40a3883b092a1de43bd871f15b20a7c31885490aca09b411e884f02b227ba3f3c06b00ca1c6c363884f093a13e426c83e107c60cc418c842506c220cc3008b0115b11b1e38d865d0aca18c414f8bdb0a4e18120cdc3f5172e111c42183e112ae214c5cb8b2910ae10f432e819b09ee14043028277106d066e18c83f5172e10dc5af895710a6111c4218b2910ae10f432e8beb084a20cc0a3875b0d8e1e1403580650fce0cc419983fd06c2149c299884f106e12741908ad109b602f40cd8abd1537153c25847e7886e0fd44ab88531652215c5cb865d17d62d7c22388430806136404c849d10760f8c54d884e887b2d7c4ab8853172e0fd4223884310c62ca423188570b021f9c31f86470c2e0b0441f82b5087a0a623f3c06700ca1fb43f387c70fd21d3c3ad877107c6100424a8b3b00f602dc04780c510652ff632e865296532e5c331852d16512fee3308602969714b45a54ad38c1e2b4a5fcc60f0c3d2fde2a48bf5844e172a5f9c9db107d2c4e035806516252fc627c84ae97df089c2e44bed858209925f5c57f0b02194c4314be98a4e2d0a4abc437172e2f841fa8b97087610f45f5883f17d2111c01b832f16be146c1fd804d10c6118c30b8bed14f2190c41d82c10322255a5f6c06b00ca1fb43e3875b15db2bb41ff4beb838e1514316829a97d3146c1fa8b5f17d2217c223856510861304261831907c21d2c3f4875717d6169c431846307fe0cc40a884f097d705442764be9806600dc30e898308a9290e03580690b2a290a4c1c41f13052f9e3e3874e97cb179c30f4be38c1e1a025f0c65d17552f7e3e3878497771f1c3634ba5844e0c1a5d0c0f909291c0e391870296bf0fd45acc3db108d2d1e2ca8b468e43126c2de830688a70b0418343f5806600dc2288bbb109e0fd4425806b00ce0194390885b08a6215c28283d7108e11642f88ba50f8220cc3f4875707fe2d7c200445397ae1c8442d884b07ea019c032845908a613dc2f887c50f821f1c3f48ba10eae20cc200808f16b12bd632f859d0ca51bb630a8b7088a7114c425845915ea0fd40358065168e1bb42bf88630c2a18fc3f687c70eb60ffc198836497bb0ffc26c8bc592961d725a5c06b00ca01445a1c34306c926164c2878c95eb214c57a872110b62eec42784fb08a6212c315865f10c611744258615178a2a36546864295eb1c8442d88531776213c27d845310962d0c57a88629687185422e8af316e12ce615a82f08e43114c1fa843716861c8443186530b2e194c32b85a70afe2bde59c854915ee18c259cc85310ae180c27b8533106e))) (q (ReplayFast.packedGroup 6 0x42c2284cfd92e618fa67dca2915b233e634487f299ef31cc16b81771662325a67ac227060133ce35986d299e30b5c1284cef8eca1fac31f4ced95fa227a675c565098133a628784ea99cf0cac2634ce585b60b644954ce3816e1252670c5150c09337e1178cb499bb0dec1b64cdb884609cc3034cd981b624a266bc6710d76028266ac2c31149334e20f8bd899a3018c02f8498999f09cc5224ccd893a169c4574ccb9196116446b484b90960162664c6ab1371331e113879e998b0c94003873099870c9439d8728972f12745cb4cc1893a169c46c4cbf8bea2372078c11300e603c406e4cbd8e7e0db265dc49d196532e630b861911c11af635e86a2996f31cc65ac7650fd532ce00b83a70672001c39c4cb186420f82657c36d0cea1cfa656c7d10f8532ae22c88a8995322ec22c88b8994f169c4664ca5922a1ac40414ca38e7a0db2650c7c1133631da64fc6170c2a22aa64ec61718e9326664c8c9b88ba118c4644c9991aa11644704c97845e093a0dcc1b90a8532561db83c106c9324e15283009923071c5f54c8f879a0f2c4954c8d81321012645c8eb0a122242644c32d098d321e109821702ad32160c784f49907071c62485409903312429f4c7f8a2e13aa63ec509143131ee4348c7310cd31e61e0834298eb31d463bc2c90c8531d652a889298e70b5c3214ac391d622444798ac3114931c61e285b50917014c2474487891601542434c6f8ba2174c29f4c6d8c26183c45b4c6b826a02ba591c5e9080228de59182529327141c28588e68fd321bc04c88988fbb1f5430f47d780a2013424447d58c22184c45541e183c215023e9c4ed069613d23e8c49d0ec91f3e29f87ad0af91f1e28585f28f7f14fc3d6857d072e0e641fc47bd89f222223ddc41f0f73146c30447b785860c023dac41f0f67149c30447ad8a7e079c2a3479f845e0b0c0bb824f13fe0c023bfc17703422bf400d477b82b625923b7c4970f56172a3b5c4f9146d1c5627d89928037017400d401d80ba007200dc01100350076008801c80631c5401840078e2a001a360c7150d811ade38a86b680971dbc025467b8ede19ea34cc79f0d3119f63cf867c8cef1e7c33b47478f3e1d1a33ac7bf0ce91b6e3df86da8d7b1efc35e46b38f7e1aca348c7bf0d211c963e987248e7b1f4c39e46d98fa61b62358c7d30d611ae63e786b88d5b1f1c35647658fba1ed218bc7dd062d077e3ee81de8ec71f743b247058fba1c12355c7e90d551a763f4869c8e471fa43b140798e4601e2384c7230e111b3639186cc8d4b1dec352475f8ef61daa393c77b0ebd08163d682048c371f5430d47258fa2186a379c7d70c3517b63de85ec8de31eec2f646ad8f6e17b2355c7b30bd91a9e3dc85ec89471dfc25143178e4a0c5a352c727062d0816379820483bf1bc40ef40798d5a01e234ec6ab00f1012e353804a8d331a9402540318d3a00c234bc697006119f634c8030800f19f4003467b8cf6001a33bc677000d19d633a800698d313fc27b85031116319e0b68a00929b004c4a64919802a24624cac49d13292d2e20f8b4a8c8b185c3224a798c2e29e2305c27b0c15307e13d8c1e8147004c051422980c208a248dc6171235057e006815e82bb00340ae40a1802602820bec01502f905ee00a817a82ff00540bf4337802e0cda19cc01706710c9600783248647003c191401b8012006a1e7c063079d0076004801c8107002c0414c658c1e1902631c52716792d8e20e8b62948714345214aef8a3a2bba1eac06b07a908ae034822a829b019c0a6414f80ce053a116c0690459052e033814a8eaf14a430446f9813217d43e087e90df21d5c559c25509e705c455984f298c317ac0ae84b098bf159c2614c5d868213d262dcb7f0c8131661ba853e98af0dd42d4853e98ab0dd41e347db8fb617d2629c01f019d31464d68ad2989f0ca42644c4d8ace14fc1c484c08fb71f6c3e14c4b82620a62624c5610ac600fa623c91d0c6131160df82968d3f1a7c0254c4389ae093a620c2030402093a61fc2df187b11a4321469b80621dbc34d4c3b88da0ffa3d5c7ab0f5a1dda61cc60f0c4130de24e88bc986b0cfc55247118e22012a338c671000d1cbe3b7872e980f301c24c472d8f7e1cb2619c1fb03f2093a618c1c5052d30be14f8296985b1d14395c7d30e5530ae29986048c1714cc212860a9853007c0624c278b4e13b2612c155052d308e2a484c298432b4c5bf85c4983f007c21280cc983b184430f4c1b813221aa60cc97315f91f6e3ee87db0c41305e2d3865a980b30142f84c158afe13aa609c5330832182a48fc3cf123e012a376c45d0dd930460e38296981f11ec32d4c0d8a5218125bec54b18051e365be878c981714cc59e4c098a661822603c3c906c9301657c87c0980717143108c01939a1e9a5ffc32909812fae14e829701fe24c25f4c04b0d3e1a325edc5490b952e962a485408e671f3c3994b978b4e22fa5c3c4b1096e127c1914b5f8316097a3c8c7c70f22136a5a3c50715e12cee11782d705150bd60c8826685e70bd402982f293fb051c57e830313fa1d5a594c7df0eea2e843114b2188ee190a3c9c7910f261f1c3d687ed0dfe2e1c3204b01844e0b241804af785ca2572568c44f089a00fa556c45d16352a9e230849907420ffa539c13705ed265627d85f3132a137a501c241047a) (q (ReplayFast.packedGroup 6 0x34f2763c3c906c13b1623684009d7b023c75e4ec38cc2165c5c54ec185a624aa75fc61508da190a75ec2c104c13aee32f86569d7311642004eb788ae195a4e8c9d10be93ad62d6847f0cb53ace08a81170c853ac62d384f49d5f082c1164ead8cb6174432b4eab86023aa63108ea7939a1c62752c5f90f922ef45784ea382e2099a750c2c115b13a7e0ff81f906013a76134825e9d3708c43b24e99828e2c6c74bc49b07460f3a74ac06d12513a4e24d85c106112ace37e8a5115653a4615a82429d1f18443114a158cc62852746c1d306013a2e1d684d89d13086417c4e87824e02ca742c51d0c113a0e18f86749d03071414e4e7f88b22bf273ec54b0c490b7e16f82510242190a73dc06f01b939e62fa8e779606100a73ac45d0c2a190c739c42f0582034414c470f8cfa1c3a738c7010e4e2bf2737cb19053139b604f84009b9b184c6e64e6b8d561f024efc17713be1f1a734c2c11ccf115c32d4e658c2e0b6c61e4a3d8b0e28f2731c30701f20c02730c38107c1397e72e830301ee0f8a72ec0fb07c5396e22c8a189cb3161c233863e9caf050424a4e55844231042e24e53854a1882728c31f07c1393e16e8c410c8139360e285409c970b3c1274bb58c2e2ed2724c9cd1c8a187a723c5951a8139164d18765094e0f82721c14717a70c0c5e9871a9c83127c3364e3f835a06c4104822c9c7b09ec3034e3b844e067271cc177033938de307858118051ede11387b69c6b11b45494e33819e032c093814a9c63157c29f4e2f85822c1a716cd4b0fc538ae190831f125138a635587d89c4f16bc32a4e2588c63272711c55705561892710c5690ace00fa70fc2791c3b022411f4e1b853e090a5e2c403178a137a70cc52d06cd385e1da83429c2b0ccc19a89169c270aec15e803e92cf18c431782bb057a259a538c6310c5e130c0858a709c231c0c2f64e0f854a331a706c5c31c1726342f94e09844e142c2e44143855a050c1844e0784a237c4166869e9c0b19145bf8b469c070b9c14b4df986fa0c8a340c16d0ad2159c11e8241020e00fa17dc60f0a96127427c85811bfe190434084d90f1e2cb44e687a90c420bec2e246818c1e152c3408df89c0309b412f4df5802e37d26fcc60f0b0237fc31f83ad002e19046fc812309f212742a58ddd0cfe1ce46fe83ad0616118c19b4dff8c1e152c53046818d021e9a6fac6731be937f62578dfb92861f8430f4df98b0213e42a581ff03f628c43c685c49bef04b40564df5875a37ce09189149be309440ff82529bdf14242f94ded88e229026f5c5030be537a628288869bcf152c2e545598d3615626f2c7d90e4610aa384c7090fc9378e4d486f09bc308841804ddf86322c926eec06300c217226edc61705b237662c4864093af15e44eb4dd7802e004c2014dd58d1a006a6e9c0310e91374616486171ada190a6e7c5150c11347e68f89149b9b371c6e5c2a90d2637262a8861e85530aa43114dc7854e154c3104dc594a22f9c20080b707c5370e3f687f11b832f9c5288b9907c6338c2004b6596ca187a6dfc1fd040206822c7c7a30b1d36f62a685ca9b77051c1834db980da2c9a6dbc177192d36d62a785c49b67144451d4db18ce6050410f89149b5f149c5004dad8d221a5a6d5c6890ef936a624981170935028e03680a29b4f07ec0d04da5884a1eca6d1c9cd0df5368629384c29b3f0f5c1ec8c989b3b1f946cdc6891ad5366652884069b2f018c64745598f3215626cac51b14411ee621287b896c302a420e8b609b270c4c19c4d9186ce13041b18393076a0f526c7c61d0cc936361958d8b8a4636262ae84c09b0f0cac6754d8585ae25026c1c0d5085d36063b1843494ff05c453f4d7f86d214fa6bec18d04bd249628181770be6249464b4d7b8a2228826bcc5650c6931de30b8c7683a30a9c31081d1051135de4ed87e50d1235ca6bac5570ef533c61178cf09ae70b246b54d718a0605dc6b7c9270be535b66b387ea9ad70a9456c4d698bea1f0c6b3c9cd13b5359668684da9ac722fc2c088c090270db43a080311026001a6b0c37b0925046608c807301bd357e09184611229357624e84fd0965356e21186069ab317d44154d499a921f8a0e6c1cd036d355e35c80a09aab01b420046838016002434180ba9aa70cac26449eb80e6100223ac47513d535461d783fe9a9f11d45298a409a53119c6944d4d8fe2352e0a38d49973212526a3c3c90925351631986310af61ba26a1c69f122a2c9c1f08321063e1a4c03f86709a83145c5104d2d8d3e2454593808100fa1a4c69686709a7f127c3384d3d88c6100269dc69f0d4619d469686929a7315942614b8d884a2e3269bc3750a8d34d602e8061034534ce0d985409a6307f4100819c9a5f0c3c3b24d2d86360f8235ec25118821af40514d2b8a461772694c6a909252d8e41d883316c6211a5ecc41917b1349e2b2862e9a4b10945ec4d2388320d9a690c1bd0a81347e0a083029a3b02644324d1b828a125268cc55d0a1a130a68bc54d079a170a68ac565098d344e2c0891a938f149c4e34adf935a2b7a3cdc55b00621e6a688c851104e24aa687c147017934360ba8916994332842f94d0b815209820bfc17f0341342639987289a0f089c55b4d058aca3414568862e9a0b15ec31881e50a8215141df8a6a9a072e642494d01864a020c35b873099ff) (ReplayFast.packedGroup 6 0x1fb44fd8def10b62bcc4298b4510ae141c7d64af38b02215c3318af29f5b3f1c41d80b3106e2d643f689fb1bde216c3f986890fde2ef4528857f094a0fd41678b4510ae089c7bf8dbb060e2fd44198491168210947d6884696b30134027883b1f8e18dc17c8b590c2e3f2c41f4fdf8a3613b27ecc55f0c692d66026804f00a22a4c5ac884a9f8f20ec0598837059e18dc035806910be183c7ec8fdf0a963f1c42b4fdf809a013c028883b10be3f5c425860f1faa2d6262dcc5b168d3f1e7e385df0bc214b43324fd99fb2217a7eec5f517c72f8c3e14fdb843e1a7a7ecc83b009a013c31b82f9009a013c02885491fae212c3078fc90c421f644cd8b5994ae2d627e4c29f054a304441f4fc78afe165432088530fda127427e81770f2102ce05988571f923f1c42d4fd795263f5652f8bf89f9302cc42b8fc90afe17bc31b85311fa52a4e22e8a929fa701ac03485e30bbe157c3324fc99f92216c4d68fd190760b3c7e7c04f009a01447e6c6410c8e18542318fc49f97071c7a64fc98166215c7e3c52f00d2019413b816103613f167e188469f833d941ff40b3907602cc167885b12161f04524899b1f82211c23183ff0c8e0cc42bf8581154a214a7e0c505009e01340288fc10dda3f0e1ed884a9f8315fc2c08c3510a53efe20e89f4816702cc7dec53308322682059c83b108e118c05988331f772ecc57e85e91f7329443f68a56816709ec21280b29f6f107c4fa4fb587ae210a7d9c051006e0f641bb89609f63048c48c4faf8c86047c2004fad80ce019413c8b5b01993c2e1108f0a9f57154c11285c4936726cc1f04fa986d2152429f4fa78a1e18127d2ce4906492fce32b82e717e53e8e04789dc9f43162416e8c649f3f0aac2a987da9f3b025c23b84009aa30ec46a844759492266c23a4f9b811a3e660b482429f2f15747b04f958fda1fac5f38f57939a3d5c1f04e538c26394a7c9c08d04853e4615583009f1f0e8c1d885c296a72d4c1804f8d844e0c227c5ca2f106d3e264cd89230c863e1e2f489409f0b08bc5624f838b760c127c0c1d706013dfe2a485bb0c6a0a7c1804f7d84ce069c1304f5d86320cac7ae4f7b8a96215a7bcc5f110b53dde07b8dd39ba60f3a7bac745079d37f62a58dfc9ee71a246834f718c5e217a7b7cea706053db65978640970b01ac0348b84966f213c429827704da20dc41d8b470f1a2cda7b5ca0b0eb13da63b286fb128132d665a8ebe9ecf01ec59340b380ce019402680b29ecb0cc425a4f639da620da7b0c319098102ce05980cc9eaf0c64543ca870c3d290e52188569dfb159442f43f388c63bf427b85f10f82292420083f31dfa13dc2f887c11492266c3e189a3011e118c035806700ca3d5c41980c71ec20c645e1835e9ec301ec1f2808910853d7e032806704d603327abc08f10a6118c0358065013220ec5e18f5706bd3d761f088429eaf0d1c7aa864705820bd27aac57f15c53bf6231806b00ca0d941988d658bea10f679b87c087e70fec40a806b00ca016c3fb8efd08c63d543e187c90f82268c4a5899b14920fcc21e884308020ffc1988333066a2c4c1b283190a56148c1f2883710ae35542c0863f0c8e179c08f8d64887b0cac21e4f5587f617c477ec4cb00d6019402884f716850fce231884f159a1f0452487c313463d544198f5700ce019478384011626023c1f98efc9eab213c56687c114921f0c4d18f551ead3d6e01886730e923d6648a8eb3079e12627abc84307fe2edc5894f55959a1f04524899b09f6205402d804f009a1fdc02883d91e0e1004425809701263afc37682031c293d4e15288929ea314bc7a7c2710c093d3615a82969e971f0449185e904a60274127811f0bce1f244a584db188238527a4c68906013d1e0e385449e7f090411e81071e7d3d1611e8f4385620acc01f4f41848208f426184c5020e0e5c79fc1f3007d3cf633f87a29e77118c31f83ff075e0ce2497c53703e224bc5f54f398a3a268279bca4907fd3cd613b827900413cce3af87f09e630e64085803e82371d8c30a842b085e190c1d5811b00de080c48b4f2f8c2a11742f887c30f821f2c37687530ec6266c5cc8321085e190c69484930236080c48f4f2d8c6618bc15c8a089e57247415e8632831306242764f2990760162793c8b5126e228a792c00f001a12da791c19109d93c8674d86749e3f0b5c48d8f1d849e2a162bf8a849e37022c0744f19879a3bca78bc25f04c63c5609980ae9e270d9c70b83629e233c3c127825102ee02644394f0f919a36dc4544f0d894a0fd40a3890b0f9a1a2457483029e1708944954f0986160ffa783c04f009a01441ec83ff08b2212a782c04f009a01441ec8e5b10953c0e14f8ab710653c0628f88529dff1854236863e9dfb10840634efb87120dda116c1eb04593be607f80e693db185422e89ec9def152c4b24ef5820203a26f9c3a31be53bce23184929ddb12747748eef1dd63bb2778c403075a1002777c77b12513bb66868915033a075c3394eeb82ea34c426d4ee982b624a2773c09901713b9619e84f49dc716ac7264ee18a7e0da42154edf8cbe195276ec6211db7179c2584ed9825a02ba76bc45907fd2c3e58783fe8e231c441704ed5812e11bc2004ed38446056c0ce4ed18582195a767c7c11336270a766c2ad0c4539be4e68e6e9d9702ac1334ec994a2)))) (q (q (ReplayFast.packedGroup 6 0x25ac20f8f2289d3102c57d440d881a139442984f91e0a2f5a206c4e510a62b34206857f0f9a1a243e58b99094a0fd427485490c6a0a7c0a38e9289d3139442984f9159a1f244a5849d09b20cc45ac8843177a17bc05a806b00ca259425785c30b8a0c6418f83cb03a606640ae835f0dae109c39983fb066d10362728853159a1f3434485ef0166218c27c849d016a01ac0328033081a13a44b284af02b20c641af842713563e4c14f86291d4219524d5c051006e14fc1ed837689d317bc25283f50b6e139405a806b00ca152431a82b50a8214fc41f8a971e1a054c1b082c3140614d4134883a881b13944298acd0f92252c2f784f90b6e127419884df02e213a40598863094a01ac0328037081a14d4197840906cd1036027804d00a200dc1ed840f081a0ddc4d5865b12c20bc2274c0510685139605a8f071682216c5e5851f0a2e215c48587c1149213947af833f09d2211c58e883b013230127afc4f5032209f4791c1511405139627384e5184d2f2e5a08f070166218c05a84a50b4e3d7a5a0c0b310c6169c783851b179602cc43184a500d6019401b832f06ce2d0428d8f229683146c27584ed1682211c05a883b013205446028a030ec217fc3818655058209527afc06b00ca00dc5108427065e0d9a783c0b310c6169c027804d00a200dc1eb8fb307b20ddc24485470cb6055458e82f09dbb0aac5578edc9c970f5c78388469c33205402d8d2d9e7a164a5e5c171179620ec58ec0b310c62a6442b8b1d10b6242c3e087cd14921a246138c05011e099c1608147060e089c4d58836984f02cc75888629797309c059886302e202645e54c278166218c0b88a9910ae2c7442d890b0f8229247588c0586620cfc20188469797211c19f8eb0963b02cc431851b184d2a662ce8a98942f163463281ff16b11b1e5978646882b2dec32043f392861f845fc40b38166211c1eb80b3108e0fcc36384a500d6019401b841510a6160442b8419065e386220ac3f30166211c363857f1b2902ce1fd83f30d8e02cc50b8415161f09b43dd4a17942e20cc0a383fb0d8e0fcc2bf84a5161e214c2c088570a5a2c72587c4630a3613ac1988b0e942f02cc1f98a1710a62d2e13987b8942f0fcc1fd86c700d6019402884cb0b02215c212852d168510564298b4b17950fce50b884708c6216c20a885309f617c43e58b990d8e162c2c6858110ae18dc2bf8fd30f9227643e08a4907e6301424a84fb102a016c3fb814502821a7c34983ff09ae14c47b14c0589f617c43e58b99092a051c419842110862b261908752942f216c20a885309f617c43e58b991592285c4194af383ae07741844aef8706126a564c0b30152106c7af441590b61b1c2bf80b3159217c43e6868915de211c20a8af305a207f41838147106602a47af4af395de211c42d80b30d8e15fc56485f10f82266c027804d00a23014579864308ba3f0a62dc1d504513016577884710b63ed416980b30d8e15fc56485f10f9227643e189a3102a016c3fb833f1442350427a851f10ae05c441b85871da6350a5eac5eb1c8910565778847082a216a5d4c26b0479105605986c70afe2b242f887cd0d121f244ec87c31346205402d87f7067e28846a08415083613d428f8857108620cc0b888370b0e16241138dbb1da60b4c6964aef90b6118c57788571636118c05986c70afe2b242f887cb17321f0452487c913b2016c3fb8d1b1e320ffc19884eb09ea147c0b88837044e3b4c0d08b638ce61a3c00d4aef8d8e15fc31b85171fa52b2627b85091f151b1e05986c709ee2b2442d850909f6141441b885310ae16545174ac981661b1c564884709ee2ea457788370a0e215c231826d0c0a1ee45b14ba981661b1c564884708c6214c27e84f9106e215c4fa87e7084a2d8e331883310be051c5ce8ad2959313dc03480651592216c28484fb106e214c1348a74959313dc1368b3c8d8f02cc36382c116c6216c2f887c912961f044cd8ac896b3127426d4ac9809e01340288b5908c6301431f808f0bce099c0b882f515912d8e36382c9107e02cc160824717521fb43f88a5117322d8c7d18d3c9753013c026805117522d664238af307b62d625d4cad31f96217a5b1c84716c6285e0a38a1696b3212c386c45d0c7d1b1e3638853093a1c3442d8b59108e118c32387ed14a22cb426d8171108e02cc69e808f12d52d66386885b0166091c1fd8b63028e2d643f88b99142f013c026805107b6285c4254af3809e01340288af296b3013c02680510c822bce30a8fc28e1b013c02680510e191b1e059804f009a0144363883715de216c386c5f10f82266c7e646c79f9e1fb43f589fb139a37bc42d86c710be2fe42a588570a2a2f52363c4a51f9e1fb44fd8def10b61fcc34487ef177a1b1c386829f175233d442b470d8c6618d43318549168e215a059c83b016620dc579879310a61c3442d8def0f82266c7e84b458a9e1a4a3c9c2cf093a13f40bb879309b51c367e38af3107602cc41b82cf0e1a141c42b8b41142a211c212846310663064323470d9f8e2ea442b8af310760b3c38687171336191c2318b41108d1c360598837044e2bcc2528fc707ea187441d82cf102a016c73183070602050414f86350a92171462d87a90f4a179c2f4861717be1bf44cd84b11c9628f40ad8173055e1c3448a4af39f8e02cc41b857f16b2) (q (ReplayFast.packedGroup 6 0x19c032804f009a014401b823b018a023c05488471d72100c425833107b217ec0a8832f06c2309c29a4b1387da20cc42d8b3709ca17c43e189a316a520fe03d8b1287eb2cdc32c83f505820b0c41f82b51e9a054c11e43f58166218c206865910b613942f887cd0d12197c42b83f5106e089c180829f166e1f0c4d183ed10662d4e58e823e87eb0fd441f8b370cb22d4615a8b4182c208f21fac65910b62cdc27285f10f82248c3e18a0b094a0fd41f6883300d2019c03282c3045e093c1288171011e06bc0d580c502b208ec31a854912ca3c0259bc85b09ca02cc431840d0cb217c43e089230cbe215c25283f507da20cc59b883f168220ec11782c3049e2d4413a883696a320ec3e686890f922ef440a805b0fee1edc1138173053e0a841518aab0c6a323c5fb4b4187da09ac4194b3787da20cc59b826b10752cde13f885b09ca02cc431840d0cb217c43e686890f9227645de865f10ae12941fa83ed1066205402d8275056a20dc31a82270a92172c2e283a5079a2aac59b8e190d3e05dc3468b398036068259bc0b310c6103432c865f10ae089c3e686890f92276430e84e500b61fdc16581730602398c769870f8e1e0aba32cc40d0cb216dc335465990ae217c206865910b613942fc87c3139a17442e9854113b6071c41f4b1d80f60224589c3e31085269e0e385408cb3269c32c4aff8bce12ba4d3c0b310c601ac03485490b2e177a32cc85b09ca02cc43185f10f862734729883f0cb220ec1738fc90c49196642d84e50be21f0c4e686250166218c42d84e50be21f0c4e68e53107e1f04491829f0cb220dc4d388530b3a13b430f8171184a28e62f48b568cb3273450584e507da20cc034806504ea06c430f81591db5139642d80b310c613ec282850910a6215c41b81851531103642d84e509ee141420644e590b6139442f85f90b9a1f0c4e680b310c61f045248923147220dc1f68833009e0134028865904d620ec4d388530c3e17a4308884b15fe2c4a4d3c7c3139a05dc4ca89a70c3d2b2e0448242934f05dc40a805b009e01343fb80510c223d2c7e246598b9a1f0c4e68e53107e02cc43187c11492248c3e4894b147220dc40a805b009e01343fb80510c3e17a4308884b159620ec57f8b1310a605dc5ac8995049e15fc16086591e96269a589c5a709ea194c198845708f60ffc4234aff82e20654717824e959702cc43182e704be195458381710afe2d644294a398bf217343e187c90f82282c4e6894b1246394c41f861f07da20cc13a85cd00d2019c03285e70bd212c40ac81ab02e228e441d8253011e031403d8089164e210a51cc06500d206ac0b880b310c62b2c17388530caa15fc5ac44e589ca216a3ebc9a307c113a60c1825e89cb28e442b84a507ea18bc3198549053e139441b806707da20cc274884312161f0c4d1894907da20cc3c4c2750bf7058412044e984ea10840448c5289cb02cc43185f1044e1f243e68bbd0d122d4a206c5fb10ad0fb620684e910be17341f689430fc21f5c30f829f09d2217c059886309ca214c1f689430f922b3442d878917321294027804d006a014401b86110c26212c41f8147092a115c52c857d038e3d1c221829a8faf1034274885f0b9a0fb44a187e10c49173605988630a962e1442b44e98166218c25283f5081a0fb44a187c90f161a242728853159a216c3178633053e051c18182c10caa13a415a8857107e17341618aff0c0910361f689430f9213940598863094a103432f865d12023de2206c3ed12861f843e484e510a602cc43184a5006a00dc42f8acd10b6198442b857d0a96394c41f8625038e3f24326854087db02cc43183ed10ae1f5c2064abd8582399c24a47d7809e013402883d707b2211c3eb884b08b2296458d885a84530c0c18481fb045110361f688570166218c5a8840c947302cc5a88862881b0fb442b80b310c6217c20686610a5a17ee0598b8310c5103642183ed09ca214c02d87f710b62b343e58b990bf6155c2aa840d0c03020459345fb89ca214c56687cb17321f0c4e689a309f60fb424e805b0fee25942578625064207641f18081081b19cc3a28e9887db139442984f9081a217c2a58ef7093a12bc30085b70cd628e4028834309ca214c27c840d10be152c77b849d095e18042db866b0632056405a806900ca0fb441b8277036206ac2fd81711626137c50187950e4e392a1f6c147016a01ac032822707da17f41b043ed847a090414f830914061c6c1f68a511626392a51cc31902b202d4035806508320f5c1b385fd1405180627288530c02216c206885f09f217c43e686890f962e643e089230f922ef43e189cd0a963bdc0598863102a016c3fb8147155e244c58d8e7d093617a422b8f8f055a2fcc41d8e551b2e0f3434981211c0d1806059886309ca214c24e840d10be152c27c84af06323bdc0ac84a500d6019457d8837044e35d451c826d107605dc300836706be2cdc198857f09be19543cb82c10d1236ea300c31909ca214c24e806b00ca1064300884706c202641988bc49473181c20f8843047a0c8418f829f157a0f8c51c8e7c95f709dc615440d881a216c274c1470166218c25283f50cba18bc319829f0a92013c02682b5107e13a441d8b39045e0b0c32a83030afe1c6c38e86fd177a25045a38847106e26ae13b8c1289d302d41368a1309d2) (ReplayFast.packedGroup 6 0x2b1414f82bb1c26042c3168ad106f20e2c45d80c311ba27f41608f211e3e14fc2bf82190b5a169c42588d905de242427f88990f921f043e687531296248c3448b2706060c0426c8251028a08941858e9493fb32e432a861919722c1c46c827f0bce15fc2cb85af0b5a3c7c425890909fe1f0c3e487c10f961d4c4d1894b14922e641f184db09b20c2c4fe86569e570b0c5d649fd821e13fc402884908ae121450c8d1b092623241e584011aaa2464358c0a101061ac435d40c380663c1c786827f1972186456282bb021618b4709838b15a20a7c7908f1f0186195c583865508ae0f1446c85af109604d424289dd119222641618cc713fa2214305886e818700cc14f8eaf0a8a14fc10981550b5a169c0a9805911b20bbc44c8cc7110a09dc0d582410c0e030c5014f218066165c6404ac5806618647838f0d188e113c45d827f0c62157c78f810901de25f446b85491e42226479588dd047e18642f3827904ee21bc44282c3044e141c6dd871b0e322f7c5f386fd0fae12c41f1831f06422b12795c6191046201442485e90bce141457285f10ea605643e187c90f821f3418f8321048a268c5de89230d120f8c562888504ea21bc1618e551636051c03e82511f1e2abc0908d3a958b186441188490bd22e0c0368ac49e43179c121823f02b209a4136888511ba142c5724f1f9162186446d4f0d806611242258e13188d3c1e0198f2b0c5d034e1dd837680f319cc338807f01a601e24b8c51f12e13c162d9865a9e0713ec37685811e5d3c0610c82110a813bf628884ec9def038c14d4ee9870e0e4c29f4cad995a17c276dc17702b93a8611283009d330ab43124e938d261a5c34f86db18c2395273dc35d06c2392e00f84269c5f10cc215811d1cf5389e2d186529c330cc47584e1588c6183c3f687eb0fe22f9c52889cd17320f841f183ff17f2188c779832101f60cd42ab8dd296ef183c5bb4df98c1e0fb45fc4df380ee03726f6c1411b2d377e5da8a5f1ca5371e0c984ec9b830b5c3b287eb0c9124be019837301c624bc01f4d839ca6297c63b4d75939a394a688c99b0e46190c31f842b04060eac5504d0d88b2124a65dce290c3d32ce09982f0993b00e422a4c8f9162152c4564c73858635aa5f8c49d17e130ae1d9838707a9061e0c3825e984f0bb471349e189062782612c36306ca0e3c1974c13841606ba602c13312b92fce10b883e97af152c2cb88ce979708bc78f4bc987ae3e4a5dbc03301fa00fa5c2c5eb1e412e0e0068ee893bf140c4ef4b79802e38520e8c61303a12d5e00a8d0c96ab20246884b5384fe3272154c61305512cee3098dc6966f18646c1477b89fa1dea58ec31119650c5618a8cba962713f46ba4a1b80c637ca4c1c6151bd9216e30b8c7290af185c59d4853861a37e2427c3bd0a8d1a16342883e9087169c2a0483f8066016241dc033143520de47f8d3d11a520ce2f3863e902b0c64264403585ae325a019c033102a210a019c033006a213c419883f10b617d43e189a3176d00ce41f885b130620ec01a884f09ee14ac29185110bf220dc42b88530f861f241138177134627640ce803302b23d74263483f806a213c2938169107d2ad60b484c2930720544c14a438a9226f60b484c6902b00d4427832b0066205426349839306216c4218035109e26f427b852b0a4617e441b88570f861f3411389a30d1200cc40a8a431bbe131a554c23f04be0a7c160830094870904121826b1e0526f64c1885b108600d442785f50f86268c1f083191065260e01a884f130609b46d2885e90c715247b083e090bf05a4501484782822ad241fc035109e00cc26148338066130240ac03502d2213a019c0350066213a3fbc2e704bd1736054826b04c500ce2a480331df9019629184c0809b1f7c6e087e2806717343ef89fb16f217343f286890fc62e643ef8be7009a00d442781690065016e3078a568067019441b8843102a016c3fb8033053e20fc12082791066051c55b83e307c2126c24a8303043e088c04083810ce637ca019c0330d1708f41218279011917360268843006600d44278625053e1734345885b04f23e6a345c29f006a213c593865980f63e622e6c035109e05a411e440f854a1eda034cbb7098901461398da4809b00d4427804d00a1019601a884f0a5201a4032819a87d7119c520404f811209d4120404d806a213c0278bc90099013e1f58035109e013c206c52b12090fb634587d8833705b455440c5854a1f6a033c42304f61822027c035109e20dc02780c510a6019c42d850b1485031601a884f0a0601464c1885a809f019c42d804d809e013402885f30f86273430f861107b2212a059c1711379019e01a8983109d00de13d8c08806b031420683ed106609e43048b5507da20cc06282790166218c2e6865d10be129401a80370cc215f442b819b00ce250c50587e10f4e39f45a3829f0afe08f4035c1530a81019e062840d07da20cc13c860909ee019c03280cd033601ac028851b10a61274257831906be103c1a145cd818a0fb45338832833703140cd85490cb217347b84659818a02cc431865d0cc23dec42f44e59d4e1eda206c3ed1066109406243f5811e3ae2062cb3710b613942f887c313460fb441980c5163a0902062cb130cb202cc43183f510760fb4419885b166e139420685f10f82292432f84a500d6))) (q (ReplayFast.packedGroup 6 0xf5c53e88d507e2234c0dd88a907b223244228821100628042f982db8c321f0c3e089cd1336376c6e582db0b0e11c431f42db85b62cec30c8bcc9b971f044cd8ddb0f86273459d86190c8627cc2398bcd8d3e372a56bc02106bd28061eb85050a16232c4418163140129f656b83d707e2234c0dd88a9054a17bc1ec88c90cd63f2453e8bcc95af0f5c1f888d3037622a415283d911923f243ef89fb15ae233463385f295af132c56b8ca70ca52b5e56b848900ae16c41e0865509ea06441784ad7899604dc653865494fb0f5c27b8c671fc229f44664aa9838620fa397cecf0be50fc61eb81bb115232244658ad7119e1cbc28285f30f861f043e587cd0e0a248c50386891fd60fc414f8ff104823fcc161889703062aa27f9c1710602325c11388970306220a7f8c3d7037622a414f807b011208dc4368147060602e416082c3011e098444b43f18e5e0fc27f5c3d711523fac14f83f187de090c1f88fce9fd70f5c0ab81b307b2232430c8f7f05120c041178227112e220c134824101123c5a7bfc2c10586225c12f8269155309ac4418d0710d91cbe1eb816111060594568815102b232244658ad7119e14140dd88a907b22324422882110060f7c7bf890b044e05643e187c90f9a282c5de89d90d122aa431a854909622d1c2e584b712ca127c69883a50702164c191872f0f412aa6113829f046a08ec3db8aa9112d3dfe11385050c320b242f98ca10f861f243e087cd08e611c45058bbd13361a246ed86410602398c34f8f7f05421a4c2e58381096d2b5e2af8ad715bf2b441f881650576090a56bc3d707b223240dd88a90c322b5c56f88d4991305a46444fd38b661952644cfd305760af46444fd384860fbc1f889d70c692f5e14d892d825e03a21f7c08b048506ee1eb892d11963f4c3e189cd07b223245eb83ef11a618440b48feb0a92188414f81bb0ace3fbe01f81c7053603f412141bb807206ec7f6c29705360bac0744feb87b20f5c49688cb17ae05a4263832d038e15047a385ad06ed0fbe1eb892d119605a42b283ee9fd3144434243ef898e0cb41f786351fcf0ae415b803e940313dc5004c89807e275c6444fe5859e225a7f1c38d0af924b64968bd79fa61f044cd83d711aa0f6446486151932270c562c63f14d70b042bf8c90925b0f5c5eb88d3125a197c7f18a91056e2b42496c3d717ae234c0e383d9125a15242a08f470b5a29ac3268f4c925b0f5c0e38bd711a63d341eb81c717ae234c7e987c112461f0c3b182b507ae0b9c44b82c1119e0f644648ef5053618cc068864d12c20da421985e9158a24b41274bd7838e3f4c3e189cd07ae0f644648bd7119e30be2a58c1c97af23243088fe50b4616945eb883f0c420bac6174fe5919215042a48c1c9fc7197c7964b4d847a2d341214fd38be63f4c7f0c3d718ce233427b8151030a220c2848a0111953f4e1eb85f31fa205840b488830a12232a7e8c1c702ad319e27b83d70a0613ec4418c6711952a8632089f315413e060ee8f809d1b07647464fcf923a18d27e6c99d17693f2621487d50c453f1e7e388870a06238a7e3c4fb0a122222798c8e90a12223a019c0331e613cd60198f349e7f00cc79f4f4580663d12796c0331e593d060198f4092cf00cc4b34e138066384a4ebc03313ad38860198e20988f00cc623468180661a02538c03314e135160198d449a0b00cc6824c838066320a648c033192132060198c8095a300cc5684af780662bda5f5c03317d531260198c48952300cc5484a0980662822374c0330dd115ce0198572804300cc010495d8066257201fc033007d24c60198930923b00cc48e4933806624ca77ac29b052e04bc77a4fc58a2e167c7e1c33d09dd3ed624e84fb095d3ece2af85429f5b041470e4f9b81fe03a202cc03308fe120402c4397806605b43e284c5072e3cfa7c9c2cf11f13e2e2f582529ef726b475f4f4380663d0a7bcc1ef02160afa7b8cd731d4e394a7b1c4931a36374a7b0c033123a15027afc0331c2615bc5ff4c058066098c2788c0509d93d7660085c298970ba414b82130cb51b9609b8c4a8967089c6dd887904f2141c180829f1cc62174416880f093a05dc11e8159033a1b943718a0b12d2248c4b284b309be093c2a6854f06161a5c5c2c5e917093d2e5978b588d8f16043638a309e5f0b3c3234f218bd2118c5d94f1f9d2a23fc30888e09d2b183c30a88de93fb23dc30788f8818700cc78389fd0c5a247408080c31b6b071c14d4ac58bce1e062828ae4818700cc0618f071e1a327c45b89fd0abe3c7c2b288ad123a113c084862d073215242f3824307ba05640a9816113c221fc1bb85070a8e12c42bf85af0b4e1e0441f88af12d22b1417784db02ee224a4fec03313fa030c31882b51e0e3c3464f88b71c260e2c15d8ad10a8a14fc10985ad107e2b1632b848507b927f601980c30c620ad47838f0d193e22dc15d8ad1114e384c1c5837902160a7c4b382c10a7e3c842bf82190b5a169c3288f1f115e20fc1778133112615141ee8153098e22b427c89fd09f220743ff883d0bce0f841f1831f00f60904562886904f209d445989df10fd2b160a3808100fa0c0c33a871d0d2e2ef41128db493fb179c3a589a312d21f0c26d84d9121205dc19888b310fe104c13b841d1405030e0198f071e1a17a42f3827f1972186442488051046) (q (ReplayFast.packedGroup 6 0x1f0c4d190d92081436e86c88b311862cac63b50d9a0d217e43e0899b20ce0b2445a8ff71151435e29f83891c2543566eb84db12ea05e402550d3919a2bf44394db79b6e20fa75ac20f1d6a18d41948e12a1a317240eb85c2a15f21ac68388809f1b3e344444eb59d6a12041a99005090242ba867c8a9112e0b0c7874eb586a63ad441f90c58b5e42e26dbc18d04cd2bfe459888d11de23d470788a0841f36dc57f909f0c5e19a4862805315fe0f6454b854502a605540d9909f06b218d414f834707b636dc1a9831909ee120410784450a6a08b406890b1035609d486788b311a221dc450822f05860a1c4a086fd0e0d433e84090cf045e1d4c44a50cf8be21f0c38282870ea6432a809d01302b94336161889ea1970b0c44a50c9844e221a862c3d9065e00ec54b8aff213e14fc8638544a0e308bc4505053813a2de25d9c22f17654146838889295ff36dc1a9831907b224d41978a97007614fc2a2821302aa431c02a8aff0b6a12048024aff8afe0f6c1ec84f70b4e2bfc85390b108892bfe828906915fe22cc81e88a105ae414a57fd0690be21f0c3e08a0b133618fc8628641208a2bfc74350c781ce2aa41e28444842714fc1098544a18b22b448d889a837316bc0dc50c380a616d2860c6250c46184c6474aff8a962bfc489420f982e315c58384810c963ac42a0820f107d42fe0b5823ca17b226c17d889e9b6f36dc84f83d90d962a5c63750bb859e224a6dbc31909ee0f641978a970a2e14c429f85450b2e054c2bf905100760d54121908b00f636dc4598979114d36de5da82c91b6e1fb285ccaa90a8142de0de8544a16b0384859cd21007d42c6096815504cd42be1a98eaca15b051c15282c317a542ae81f8242a1530b0c45150a784ce097c1358c6aa14b097c0c6883e8c932cbc3244e87916a0b5c45140cb819e3a1c06550a3859222b2850c2c91169427e2238934924b22d445182c3124942767a1829aa137183c4894c5588fe16b462a508f8b2e150283ecf01037e11562a0854506ea16d21a9d07d097a368422a907d097a0d4c1ca83d90a46423a84cc4390a7e0f142da509795a622a2847d0890cd2423a84ac9ff1401424e7538622a12310e4328853e88ab41f4195907d097a0d4c1ca843b211214fc2a28455007e19340f2897ca11f3c3422a508da1121152845c243047a09ac04650898212042c121508784d20902842c8a9013221a2841c2190ca542063a988a6a0ff09ac120507d86a60f6449a4925916a228c47888fb124a223a83dc9db115936de37e89fb0be622cc44688ef1b6e228283cc2a513a1406e10c901aa0ef3d0c12150758a5a146c2da506191ce23f447d906111dd41ce457858111613c3e44b8f0f11051a0e34187f8a0e322a457e8868a0df015c178506d84ea08fa830c2fb11e90d5601d803d057d0d4e1ec835306aa418425e906520d6071c2a085110a4616d2835c215038307040ab506585d20bac41f505b9bde22421aac353068e0d5418c84f720c212f4288852b0652149c291905b1e0220fc09b8f01107e04cc2099065058219a4317905120d2419c3f687f313f61a242fc88f5111a22cc47d8227192541a663686171169419e3218641208a160482350659e0241640ca81570a7a194c33590639c2618d2830c353152e417441f82190a7d417e3448a00a0b7416c82ec137025e111282dc83f107608440ab505985de0bb441f505782ca00fa81fc0fd01cd0d4e1ba835292f325e42f84353a07e015402b82f708fe0d1c1a985ad078d415623f8444a0a7190c3f68be713f617c41f088c2a0a323f43a988c6a09f26444754b7584562dd25a0c2771681413613b823ca09723fc23188d2a093118c465504788c62332822c8f908c6233a821ccf9140141061f088c6a07f0dd47a3503d88c6234281dc23d048609d404650398d121e2a81bc2b9007d40d62a4861ea06700fc1b98c80a06315042b08c491def3d0c77b502f826604b414e4985842a0be209fc4fb130a2d62090c13f092a048405e502d8a962b922bbc2bb0aee18c2693c4471a4d14962928396a05708cc355502981b62c72813c1852039409628f8fa98b4e2882389c16b04890b8638982e09bdb3ea42154cd99bda0c1a06ac0d519b1408e54b8360990b1214241883e87e3197c1f844118326099c2088c848e131c2414550218d9e037280fc5a51dbd08a637b82289f8716c47e1426585de02941324ecb85de3b2a80ec51309e1406e10585e0a0330f1409b8219107d405e7468223034540562f185db03da08aa809c6db0d2d404605582ef05e93d267a487e4a01f09a45af500d844e300a805c2a31b2d40262858888a00f1a7c346801ca00b19ac32b4a058a1628145004b3b854a35ac59d8718a00716b432d5001939a30727ffc4ed03261a127fdc2e70cb539de73b85f08c5b18b47fd4ffd810a08fa7fdc23f010a28227fcc18b04c53fde231860f1362188c2fa87c10f96266c5cc8b4f14513fd637e86ad09422eb2622c2b718893fce299841f04e218227f8c2691e7d2a460c18f1687e32a441f88ece9fd7107c7f0c52d17f53b3e318862f089a384a6e5caab1b2d319e2b3850f19d213b40698bcd82aa151a59dc9cd1f9128061138dba87e315d470941bb94021f0c4e683d707e2234c0dd8a7d93b622a2500c3d70be628044678c67119a3f8427b89869403) (ReplayFast.packedGroup 6 0x125424981c91eed347e2f887c91296452c24e913f0f86268c6588a0b13161f2c5cc861d1a36347c31c82d320c6136489a915f8742124a8acc39b22b2457a21fc43f0535457e6f78ca10f82229c4cd8643058231128acc49d1bde2dc43e187c90f821f2c2c68a0b1346252c4cd8b99131644fc66891588737157c1b983d308920e6a8aec49509263acc34f8743079e0c841c184aea2b3190c520855f05a644d4831914986e640de1e9839a988b456c6229036a26b1ba40e48d4299cb44c40b385b709ee3394403884d104a23a430785f10f861f043e589fb165227344cd8b9917f2188c31f8a41092607742c683831eb533968989135111e13dc41a88190ff6183c2f98b710f861f042c5858d139a266c8a9913d0c850aa61548ce4a26f1d0c1e75135893a44c42db84f71bde1f0c3e487c10f96282c4e6894b13362e644c5913f2296334489a88c50c1e454c8a18a410c860b4c48a869f0e8644da89acdef0f92252c8a5849d227e1f0c505898b0f962e644d185b72292183c68d8cb11a3e0b4c31c84d909260e8448f4d1f8f82266c63b87cd0d12191c89a858b1a3d45263328def16e245242bf803d0ac20dcc1e98b7596ea17841038542a2931f0c50587c11336190c8ac8b132291456e14c829701c6451a8acc7c91296452c24e913f0f86282c4c587c1133629043219149227b27348a18ec0a26344f489883db208d44c6898846307b6220a898c4f70be644c423183db117144ce3e58b990f86282c0a38aef09360e047da51318f962e648a784f722621f0c505877b093a1f244a5913f13161f3434489d9134644cc7c0513189ee44c28abc4ad0ea545563e187c90f8227348a1894b13362fe450b85572299454e2ab82ab187145461e7849aa2631f244a5914b093a44fc3e18a0b1316268c2339130a29f018c02f849aa29b183c2338469122a3b34339514b82ea16345ac5149858242847a18c10a26b1f3434487c3141644d28a3c1bf007d45163e189cd1d99450e4e691418aaa2fe289fc017002a137a89ec16707b6412289dc58d22730b443204f9186e60e6a111c2231f2144de33983cf028a125a68fc6730e1e347a760cecd1d8144d67c0877aa26711a423382d122621a8c3bd815b03ae077434881a3156e006a898c4691a8544be72e8622a25b0c842aa84aea257051424d512985820aec87582b51e9a279c0718a09148e1ba422381e322253fc67f8835521b5059e25c816721db15944de509782de1ba431a4fcd976a229a580c89f19ea21f2340c08f04c5059e340816711fa13dc87646818972425c34081671f9a22cc47d852311ea223489487f30d120a9458051299f9a148c0b388b311de43dc47a512781262de2806c2a52019425e7e688ef0a4623d42c08167116623ec25c88a112361fac4e6909702da449c26350979f9a148c0b38aff11f51a06134816d0d02131a7e6d09702ce148c27b85f120d20f6c3e0899b1f9a31dc31e9066a24f1524729509782ce22d429184f70be222bc45885810f82266c1ed9096897712ec2b38f3ea24b128426c445582aa063422a4da782ea369a25cc4b903dd059e0b391238ace3884890c0e3223f3d0c6da511da23627f430788f111461604797511b8c8618fc1a98581057540ce81988fca23311fc71345b585ca0b8c41f41678a463d1c0e3911706e60dd42a08167007e16d40718f011725445e7a381c702ae0dd42a082170b69298653086409c9b166c726511586ea166429f4c9d807a3272889d089211543d61648cd4a15743d48554a5f94be23f2888c88102ee225286cd0a9116925ee4bd83e0a157436447d509f9ad222da77ccef92155420616188aca0670b3c4504f9394aa226a5dbc6610f0d12f61e083c509e907060e0818f107d0d4e7c9889e85770b3c44e41ef87b207ba107c83f030207020f7c1ef06a6083c7a341c1838220fa109c5972065083e1c48a971e8612f414b829920ee06fc5db41ef8576420484f820f0c6a0af4709838903de084a887c1550a81122e02b848aa21b23c447488f7111e228c863c5810f2541d617d88ac926b24d447f41938326097a109c2130a7e151483a8055218d442e3f68c74a21322dc47988f91122331c4524da18b02138249ac8b711e623e44488e0f114907be15d820f0cba0f643178631126a1ba40f78da085770f6415d5107914643cc882c2c30dfa1c6c2594da3a1e6368c4ed5103910e4406707889aa1ff0b0c44e42bb841e42041978a97057642360a98544a103149c1074eb5854a331c44a42bb80760d54345420f841e3ad484684470a56144422586e9097a0c6427b9081116623bc44688c321fe228415d908aa1ff43cc3eb86faa103112c3748447210217c415d908b048601ec3e187c11346248c1f488bf21fb22048798894a1f719ac58350f998da188a52fc8b313b6297c5da50f78b022ed287acbcf2101423675a820f06564232879c17712ad42361ca84bd211943663a988c493bf179c309887f115e22c44ef88929d6b083c75a90d90c5e148c33450f1853e43be03d8242a1db22dc5e788fe99ab335445b50eb859222ba873c13521cd43a681e88fca1cf04b422250e5976a425c45a50d9841e148c86c50e3976a42ec32050e188c622a286fc9db116d436e134823ca1b33ad4107831909ee0cac28883db21b223f481e90daa1bb2f3c45b50d98be2))))) (q (q (q (ReplayFast.packedGroup 6 0xbb432a4c7985de20fa53ec1471dcd17561748c9086bf17a43098251112505261ec853109ee059c8ae85970292174c23d85f10f8627342b08c490baa152453e832f21662494312829f1a420084213835f18f2194a690c0851a42090a859c6552157446482c4d2182a6151c220865288f711ec3294a7d8ac2158c62482b301c60f4c51581531e7e090c042827c829314c40a4421394fa234a0a4c1670b2e150488a8153029244a424091551405052610981670b2e15040a990b3007644f48ae85b709ee02148948481029242d4086829f07b641fc75685f305821f044918d21124a17cc3e189cd14fa1f3434487cb17321f0452487c9129627644d18a0b21563d6483d8625095a12742ab91209a4322fc87e88a68427059c10981670b2e34827b1ccd11ec544866eb89c91eb241ec4ba912d188a276c72f855b1dd621fa859d0b3007644828a4c3730a7d42ce89e81ef02ce165c8a490b2a27b059c89e915d8cbe3a728aac27d20b23ab289ec1670b2e44f4084810b0a8245460a98242a27b327410941f992962ef42c28b5903f217126d4c5850b7236a448a5113923a112c86fc9330c65426e1668bac9fcf11247f38630a09f112431742a9893a2b920b3c16705523b72815c03b20c60af411e8243034e03f4222853b02ad3c36042891c9dbb19a474ecf0d1e0d28f673c83331232094a0b3ca3d055223e40b388eb11fe23cc830853509ee3a7443d83db11aa3b741ec88c69dbb2b343e18a0b139a051c2a587cd0d123b743e08a4912461f244a58bbd134612748168159105e204443081970c0244b41f189751cfa286403d829f08ca091474982691149048600e81209d3b28f40b388eb11e6127447f82a911f2418429a84f704ea17c481687c302b2268c4e683d9118e39f414f894904892fb657e88a4947b0f6451e4a8b8aa22fe251ec2a902ce418429a8a3d11da238c84d88f0947b13dc51e8807109a209447288e90b02183c48487c30f921f044e68bbd13362fe47d58c650c7e1544168914c947b13dc48f8a8b11ee17c42c087c30f921f044d18bbd1296266c524876b146205c451e88372096023c88e864704d22fb251ec17111ee160468b885d105a203c1fd8e9d0c8e28f423483e30ea60c7c19b87350e721ccc33f82210b8a19c42a7807f0d253a7616082cf1d3a228a545c2fb0c1e215440588290be21f0c3e0915513362904505898b139a127431f86430b02163442a88f7151644f277bc8f721ee22d2081c103020a08fa760c86913b621e248fc8c105f623123ccc8cf05f6234a2ecd02b0cd90e8e2b08ef68737054c76042a987360aa42ec84491c250e6e154915d073618cc2e9863487370e6c0b3844707461ba22adc6930ce61a7c3a2814122a10e8e47e81c9116e187447984f7118e17c43e686890f962e643e089230f86268c475849d105e204443085b70a62224487988a507460c84899904f07d221ec0ac807b20fd0e8e2ad8d1b028a0a8c24d830307460b14163891e8ab7282c34d87990ab612c40ac911285530e6c15487df22c2437c47f829f22ca152431251659e8e458e1b98f42a2c3457486fc39b11fe0aa43ef90dea2bb071c608829b025e038c624912885530e6c15488fca2b7084414c40e781ce11122ecc55f03de418c78385d91f2145660a380829517155c57281d918710aa627b8a8a854f0a9c15451319d6612520ffcb5903fe1902153c557054e30e25f1cbe30be144a688a883f0b3642e27ecc5f10f86273483d4f5993b622ba1cdc53107353bde1b98f469d830f4c21fc3730a890f4e77b803e87370e6c2af843f073616dc62483d902ce23bc473888d11f60f4c077860f0a92127442c882b101a13dc4618bf907e63ddc3ef87d90fc619cc596899b17321d148a58a411eb10f4e0778549093a2164415880d09ee0f64461846708d22fe41f98f770fbe19cc596914b12290e6e1e981ef0736384c83186310dd217446904e6f85a23b021e9c3d907a52dd62c5833509b10f4e21f816711ce23bc46188fb1fb20f4c6e888b287a7223447d8f770c1e12742db84f707e644a4672803d06e60f4c5ba857f0b32166c31f883f0fd603947374b758cca2dd2894c60f10b220ac40682c10c861fb43f587f1165a27345cc914b1d9a00c4339874922520e742c587930b6a2282894c915079e050424b4fd987b643a21f9c55507e644b27bbcb131222454a7adc01b0345347e58d887899cb3d0c8ad4ca1839200fa622c05f00c20c1a21fc3d902ce13dc8988c451112238c650855f03de0e6c2f887c1133644a43218617087e22ba650c809104e21442db84f711e2183c65083790be21f0c3e087cb13f62ca44e6899b17322fe431f86431a523392650c8f109ee3282672c55704063d6a650c60f1bde32843e187c1115e27344cd864305822c648ad4c45a262059c2db84f719ca157c0f7839b1a3e201c42688bd0be21f044cd8c450bce185c4568f771fce3f627bbc5f10f962e643e4894b0f86268c3a98493070245847bb4c458c860b0462290a29a3f157c0f7839b0b6e13dc68f88810be21f0c3e087cb1416266c5cc91590c2e10fc43f5159906a206424e863f148216348ae4d1f8abe07bc1cd84f722b2185c68f88a7087f157c709906301861ba42e881bf087e3eca68fc55f0be21f2c5cc8cd11a3d45862c59135874213627bbc6e907c6) (q (ReplayFast.packedGroup 6 0x38048528151014a280a51cc49d11ee23fc82590690b0218fc3f68a51165a20dc5188b35011e05c44b588a28f9f052429990752056052427b87cf0ffe20f445888a910fe229c45b881d115a323c24e8d37112605dc11391010dfa2cb459a857f21da28e432d5101844e1c6c3d487df15562d1c5fa8e7d1c4616141568d96a1db127430f8dfd19761f7c3f087e5063e08c45288b2d03f21a2433889751556245269bc8ad10fe09b469b8bdf17ce27c48768f7e9a6f1ea43ef8b471cfa15fc14f865b047a41640a98d368f9f40ac83a81490f9e23ac47288bd110e4404136907b0fbe2f9c1f1807b048208fc0a8816506aa38042be8ad720b11f3e309902b029213dc24e87cf1d6a45ac2a582a51ca62df43ef87e30fca2f7c37e8b990d12296c8b8d12d219e357e24e8bdf095e0c7c596913f0d5a08bc119883910fa3bbc33882271a3605146af8304a2d7222c44f91190df643ca75ac8c11d6a22023e7c149205641d48b884f704da1f3c309917322aa1f7c5ef8be722d545ce24e8613101620a442a888b22aa1f7c3ec8bdf17ce2c4c89683e107c60c7c03d85d9048208fc349816506aa03bc01f47cf8c262304440854b201a15fc32d87cf05de41641ba91670076039a8b8c49d0c2623e4463854b1976187c11787df114a2f7c5f3826d22d727c41f190ed82b201ec1205075a05605240fb835ba0ea22c20fbc6370cce413c0fb835aa09f09b4533903b9406054478b41f78c6e1e6448f82fb1016215482281f7113d40ae2968148a00b411c6e84f9193fe43ca065c08904f2108c0654679966209522bcc7270de10d6e8248dd083ef385442d41ab8af2413a0a4c1ab097243b40d584b9029207dc27b88fb06b645ac2bf8678927b14e40ab4679911a22cc30988f5148640321adc52b035707dc49e81490a6a22cc0b385ad0b5e40141ec83db11a242dc74e81610c9a40ac33c891d207622840f79063053e08b411782c306e63e442a2844506b606cc0aa80d103560a1c13a870710ee1bf44a050b78dd210ec2b690b6a00b07dc49e81670b5e16b441f88ef11ce12740a488b311ea23ec309854b1ca61f7c8029172927b052429a917122d51f3e21d893d0f9d1c261178613054a394c1618708a2e7228411786ac96fb08842c28b7ca1ab22c4578887ea1a323b444f90f3111541be0b690869eff0f8c4534e39917e207c42088b9175a2252666c05520dd0d7e176865a83ef0d7c0a481f70a6a159425c89bc851f22bc458887f044e38e20fbc35f03ee12e42b2816d098d07de0b391730b5e16b42bf814906be187427b842907b20f6c2f887c30f921f043e587cd13461c145de894b1492281c34481f71d3a193433c8ccd107e043c0b0902b123a40ec0f79063053e08b41b98f91088a15141e4835b01a206cc0aa81ab04ea1a0c14785e90bd608bc1469119112a20e47bf428f8be21f3434487c114921f244a58bbd0f861c144d1828f050e179c86590cd1bba3dfe2e490d103f60b0c7bf889d1136206c4ba8d429efb0dcc0734ccd8afe18dc45687ff115e20f4666883f1152224c5ac84d9021e05e486a8b790de63a6a33cc3db04d23df454841f787b21ba4225843b0ada15140a981e520750446180830303ee044433c517386be45c63d69149123a05848155149a292418a3d6c6e908761eb28b7c8ad115e414e24e8cc898b31ba4315816b21b52b5e2d68c5893bf109c56b435fa2d615fc4ef88f106be14ac44784f70be21f244a587c11246059c2d685af107e043c45a885d101e05241ed88d3200a228c11781771ae2094c27082d520a5277e1af852b22d6059c2d785ad0afe12e40a484f70be21f0c4e6883f200a277c81a89bca00b0bbc8024e3990fe38e4449511586ea1eb21afc35f116a44540b384f722d615fc2d6916d114617c447888e9093a2174416880f09ee1f243e0894b124613641ed88d3066a0ccc795516d8cae086463c516b82921d340b351698b5a459e1ba87ce86bf059c0a491150cae194c1ed82190afe0b0427b85ad107e0bbc2f88fd90f861f241af89cd129603247ac915516b2127430984d9107a22a4449833522cb0ccc4a64f2b845e3caa7bec83f014a3df28b0c93103ca0afa1afc7c30f822734491835f22ab187c31182a5191d44f647688e3115e44a62a58e52a233448444f493d86e624f288ac1490cd542ae01d839901cd407e89e88ee8293148c0a44ead914e444464b88949c9b15040a984c6829305240b38ead00b239342e987869d5b059c756816702920ba4175883f2232059c0a482e905d620fc2e991148293059c0a490ab136e407c02c50ab82ce052432f90ab00b219441088fb308721b2a855c9b702cd303e62491148293052445988fb054a184c47788e7093a20ac40685b702ce13dc1ec88c30c461f7c3ec87e317be2f9c5288b2d173244b460783db11a20f841f1831f0d5625d4038822f0ce222843a290ab22a9303e27b88fb118612744598613054a188c3ef8bdf225a1f8c5cc8b2d14a22f9c3ec882b101a16dc2e89129181e23441f083e3063e1aac4ba80710ce21d148aac3cf1d5a115c24951298ba623ec4598613054a188c3ef86fd0a62223487988a105de44a289ed0f3114134ce1528613139a1c1472982890a9234ca890c22f0ec943f604f8b78a16b15fc7fd50b389be09343554a7d9146234c53e88789a43) (ReplayFast.packedGroup 6 0x23c446983c311fe412c8508c770fda1bf452883ff06660cd41ad918b11450d6e3d9835aa3172174416880f045e2eb20cdc2c3028e026456387010dfa281c38d80bd14020c1c00c888f0436066a8c4ca6f10f1461e4ed87df17ce3e5e7cb83e0a303161448a517d86b611541e18c6d22fa460445b87b3230b22a42318f9518e9460622a8a2d2302460e136903aa30311541ad83c322fa31b48bf86670c0a09dc49a82c91f2a419a8bfc55d156945f651688c7117231b445382c914521fc45cc8463161621aa7d8c86d0f9e21ea537c2791b490f0e1ad83c30f6709b46d2903a878729641ad84551f621ecc5378f35078529be53783d5077245f21e1c36506860f0c8becccd0cb53ec61ad8fb1084a17fc42f51778586219a8b8c27b1b493d768658f5c9f630d6c22a86050cae194c10c8277032a05a449ec93d09853d7645c889510d635ac703c9ff158d36b61368604958f08bc563498b86620f241ae435b86b6262c45a88f111ee36b4136827704f2228c447887905863e445004dad931623a446288b506b61154304842510f245f46ce903b11453676161822f11e2051c47b885d101e234c4a080990df61c0437e89a3140e1c6c65880bd09660c0c72f801d803a0a846d6498b86b63674136827704f2381c4c591769c0f22bc89e8873113a1f943448c7293170d6c6ce826d04ee09e41ed8e07131621a45dd889293171274703861322aa45ac15287df0fc21f8c3f2854b09f22f7c37e8b990d1207e44c591709c0f3d7445f4d9d88aa18246ce842520f61f9434488ad10e231cc703889a9b3b1154304842508aa0d6c6ce88af227a21cc3f2868918e62274703cb3d207536766ce845506b645fc4348b3d177640ec4494bbb9152051c45884f9191e207441e87ff01322eec2f491812182388c1568fb10eea126c24a83cb079a11943498d971c0e07e437f4fb19152026441e87ff093a2f7c5f386fd14a212bc7bf825304a22bf47788fb0a30322a404c883d0ffe12743ef87e317be2f9c37e8a51173212bc7bf825304a22a9c57e8fb1863e01f47d84bbb8132051c27c849d22aa37f465d87df063e08c45dd867121da02f43478227003945fe22a8b3d06b6367430991550fbe2f9c5ef917f045e0f8c03d824102b227c481d889ea2ff0d6c30991550fbe43ae24e86ac9b3b0d6c45388bf1182184c152854b0c421f7c5ef89f102b2280a6cdc22f1c2243ca6b9c22f1ad6219a1adca591b3643ac6ce835b11fe09b413b910c86b70d6c136827704f235ca875cd9b0cce11543024fa3923e22f26cdc3db1b3535ce6b988a51b4622426b9c9db0fbe1f9437e86891ae6219c87988649b373e8c2db900504da09e46cd4fa39f4623c447990eb1eb231b43ec899b145245f44664fa39f4645f622a8b3c9f4716dc22a8609084a40ec6cd408d81fa02326cec2791b39378e4a4823e9b3745e47d18d9b1bc545e68bc88a69b3b22bc47888f321d621cc6ce8f589bc723fc47588a518da378a6cdcd9b1146234c825917b976621e26cdc2c91ba2276c23187e51b3621b28bcc8c5118e1f3c45c4fa38ffe20f47d188a8a00b22bc478900511e53e8e45b88b5115a224c70a805a9bc7276c24e822f1c511f3e2318dd088ab0f640a4c4550f9e05246a2c65d1d3911560a4852708a906ae6a281ab1c252b0e6f183e088ab05242998fa308aa05243e78d3709ee2b0c45788bf11e6238c44e88890c2e08bc16b83db11e621444138809119a411c83387ed0fe22f9c3738a510d5a2e646588d3d15fa127c04e86710d1e089c68d801b1706068a7d1c1490f9e34dc4768533158511560a487cf04da0f6c22a4ac382921f3c69b84f707b63a742fe8fa308aa2b0c45b9169915a21fc8638892958713dc66f8cf7158644242c0902b0f26225a884c227102220bc452910921e60a8415186ff0dfa2ef40fc871b1b962fd2815c58108c6381266fc891110e21f430b8581176a127466f4ac399ee2b0c46a90c7112d33de47590491136185c67b4ac389ee12742a7854d205605dc8798cc705861bec37f87010dfa0a8c505894b17321c6c52d8a31227e2b0c59a8c450ce60ebc6d4502b893a22943fe88391036185c2c08bb508c62f743f687f1066629443568b991a7a01d468d892888ab3a7469b84550ad624743148f3f047e05440428f169f4722c447c880b10522154460888b11ca41144678617093a31dc8b587ed0fe22f7c5f38a510d5a2e646588d3d07fe01d468d8455066615247774d378cc615dc37486ca8f9f0f640a48527029214cc3e78fa32056052445f88f111da238c2a588af0c26187c3ef8be707c601ec3f28689111234dc207889c9a6f09b411f8d3706aa45a27d1c1490a4e1f3c45788f31f46227416b902b11e2184c89e87d913360f6c8334fa3a0561f3c0a48ad707b623c44578613227a1f7c3ec8a51133623cc46690671a7a0b047d1516da2da194a8bbd07511c945b62d6916ca2eb0bb46be517391ee160447f510791ca160447550c380aa430a881c3990af91f3e1ec87cea14b38844de5075a20622b27aeceb5114d1f3e0a485270f9d2b5e25c826d097626f23e7c3db0f9d1e363c68b3494733d7430f435b86b622da22ac45512d638040998f0105ed1f3e0a485330f9e23a481588f7116a052427b888f1472441c69b80550b5a0dd456b90ab22cd34de136905913ba))) (q (ReplayFast.packedGroup 6 0x165c8798d330df503061ad84570182233445781f7091623cc539861718ee1fb43f58a511a7a023c4ee9121113907de45f88af06b6115c4668d5f1a8a23c2060c35b018222a40fb825d11622eec24588b714e6160470089dd02e2023c69e875d14a2252c3f68a3109b6439445684f723292eee136835b08fe1204363d175107d097613688a9114e34dc45a825d091622dc53989dd011e34f43ac89a3139a3d0212ec47f090244420fbc8a9107a1ffc1ad84571126066c45881f7116e160416786470fda29445968d3d15fa0ffc43483350666307c4a6887f0a02136a0fbc19b1162224c454835b08ae11fc240883f03ea07dc43f825d041622b212ecd45115220f43ff881d116a419c5f38a511efe10041ff806d21f907de45481f704172c44537886883ef229c4568afb13ea197421288b5177621a20cdc8931152229c41e87ff06b6115c2db8d37116a2c4443491a1116e31b463a8e15115a14848c240c18d8e07dc1ad819b091629cc1058c711c0227740aa825d18d602140608a131ec2199a2bcc08f1d921fb20fbc6c70416066c1ad845703ee235446788970c2e446c3f686fd21e6220c7d88c1f21a507de36381f70af2183629391948af318341ad86c70416066c0fb8c710916115c67b857919be40ac2a49074a05713e48159108a0eb42648a4460d8c1a3ec613b8527175d18361ad86c70416066c22b8579003b307c8b2887b003a23aa2bcc8f90c2e446c88c87ea83ef082c0cd835b08ae199c2bc8279183e109449a860d0a4e07dc886419b9a8a066a738c87111361a1e3438afc83370d6c22b820b08fe12040cd8e0fa36620fa6cec9a3139a2c646f14d5f8c26276c3ef87e317ce29443568b9913920f841f18dd71e1208cc68d84950cda051c35780828337357c469885d105a20fc47b88a303ea2fa40cd888e97d3140411390f30dfe1c0437e89d912961c9c38d89750efe2aac5f4419b91a623dc29989f5084a21e40cd8d9d11d1357e3098e7122d6357c44b8d739c1e220a6afc61322d635cc13c8da520ea13e42a59155054a37f43ef87e30fca2df4007832117321a246af4e7193ea10946b9cd7310ce38b44ed4d738c2608bc35587d913b5082e1ad820b1a6e122c5398d731c0209b42968609084a3c8a6b9c4570af209e4507c52d141d15e62bc88d311fe45ec45145798c263ec48cf85791ba222922bcc22f0af22bf2105cd3706b611fc24091110cc21f9c22b91a10a5a082c469888f114621e473890f2841711fc24091110cc2082c8d4883e84170b0480c82f1041635cc2a485dca22320fc17691a89ae7394c30987df0fca1ab43448d728d8f0d6c22b91af118e31dc3f691791a6e1b1c45e8527222246d61368baea2231bf453791908d8f122c53988c1118e0b2422b86c7222205c47005111918e0b2446084570d8e12948698c1f222146be8d78d4511891e3627c878d168d46be1ad848108fe20fc8d791b49d6b3ad48dbc26d1b4a3d7a8dac35b090211fc41f8eb5236709b48ba4eb59eba3ad48d8c42513e946be8d482ed23423d728d6c5330c0546ae2b2806b1a71424633085970d96157c8488654a347468c8d44bed97da21ea8d4c6610b4a195260fc425003e14cc64a848f026a04ac60f51a78aca39328d2c27b18193d3e2998f4ea347157478051a18a5a10945fd439387260f528cfcdd111a94406199875a9ec7002c7b150678a964402777c4fd1ddd40ee31b9066967709fc59d4cb58c2a32d27afc3db2075104617684109a4f148c7af4d059a4e341223dc5a708f62c1c5128653090a20ec27a883f0422151c780838d01a53a4e7928e929ddb13f4776411b8016046a688c6151a21440628391009cdf183c7374eef9e4a3bba71cc8011c712e1e7928b86a01b184c8064ea58a0e3a926a7c3351a9d31867928c6096fb13e45be41f989f207e2858c12f216110462d98410925f14ec4974a1789f6285a8a5c4fd2295270e30a89c2a05b1414816519d8c2210ca712c27f1c49466e2d785d4a3330fec0dd50f584fe43d2834c63720d100ce0f980329a87153c48487cd0d121f2c5cc87c114921f245de87c3134635542328da91a860b1411085c9232f12441834aaf83a6076c55784910b952f4e163814117a5464e02f80610611463e2328e56a317161474f84da8d4b160c48a436f8e4e1a941ff846106dd460e168858d0c8d0d6e1ed8455145a11541ad91952326462c8c785ef232e460c86988af115221a4449858108c6306479750d38c2e43d48b29067208e22743f68a5121a545962c08617176a1fb48b28897119608bc87551658b0245928cbc8b1101620a447688c1119e21d482288e50c2e12740a38c770fda1fc45f38a510d5a2e6465883ff0466126455383330ce23dd28c9c45506b646545169192a32b159455a5193a31621ec8c788f9118e23544759183003b051c4308811116e33544528ac701321bec38086fd1346281c38d8cb1017a397c1818a0100393b1e1988ec6989f18a46278e1299db233c43a904519d9464645c886b158e22528b2cbb50fe22e643f68b2d14a2118c69e8ef319a212541ff89e50796051c439886710e213e48b28b5899ef33dc443518f9a6e0d6a8c6c3510bc9462e6a2835aa2fb1b3c06f4c1b983622e21adc3db06b53d066f1829f21f12ebe0b48f408f6714041e1c177175e2cd21add17d116a) (q (ReplayFast.packedGroup 6 0x14846c445fb85d6195a2f6c5c5163e0c22245c54f1b2d10fe8958672865f444c197443985823ada1dac2210b890d6e00b8013002a2f12197cfe70c5d0a161429065051a466c41f428d81ca2e4a142c3750b5a2582116cc9d22050816562864283ef1e6446541b9a17a228a0dacfa3118d06ae29489a08293184c30b88fe80d3185c1178cb680b3268c7ab401d803a22cc47788d1118601640b390e900d2127466288e7232a23ea034c8d111fa059c87488ef1186185c1648c770fd61fb452883ff1a7a1fc45cc8d1b0fe61a245f384291abe23ec03481ab0cd215bc2618d27212d01a61998705118620ac42c880d11ce32c43b282330cda19d434986d30542046414681cb036a0c140a08b7880b3007445988ef11a2230c02c849d11ce066c47d8cc513b6115c3ef814917ce05a4034419b8aca05a4073d1950972131a02cc01d033623ec07381ab03ee01643258565037245220fbc01d033623ec07381492329039e00e88c3033623ec8ae88d111ce24040fb80c3040a115c23084650292039c47a88b311de20ac42c880d114208b4446901f198e1bec37f82a30542268c4a58cb1166a19cc8c0422d9166228416188f511de20ac42c880d045a09d443b8147158e026413286fb0e021bf403e808113461c9c38d8cb108060c1c1998225125108b645088b30bf601ec1328877010a247400f822d0dd218ac85f4265828e2b1c55f8ee6840b00740cd88fb03ee030c102835b01cf00748ae890104ca10fc13580e684cb09a42454205803a239c46888b3033623ec8ae88f503ee030c48088a10d0e21dc102888d04ca11fc240864b0f12021448e90b8837310e437486270371099645988c30d0e21dc13a88ef02920992102c8a1058623bc4158859044e407c6638be902ee1bfc142858504090996459868710ee23d44158859101a17ec00f807b04c908b631a823b14e606c4029822c84cb0f8c3a589a314921dcc20083ff1a36124c04e833106660f241e6892906c2153c18c866e83ef0074461819b11f6457448088d103ee115c13285ed04d609a4073c021003a109c0a488e711861b1c612834300aa0eec1da80e706ce00ec19746c79d3a0084225862b211605643a78319184a385c1b345ed803a230c468845704ca10fe21f85ed0d8e29cc31a8f0d1ebd17b674e86e90c5613a60b2823c887f3a74120823f02a6384c314843e89173a7462c84e884cb22cc450822f0de217b44d48703203e2b1c446887704ea122a0fbc01d1166066c47d915d1202239c47a88ef10b2203446881f711423a74132835b8c9e11fc24080591afa09ac6358db684cb007447788b31186066c47d915d120223444068859105623d447381f711420524132826b04d221dc2138021028e0d6c1198757092a0f843ba831914a22f0c1b1435b8de21d6c5cc8331180d0996450826506b529ce15e8f7d1c251b1e1778261014a3d7a274c5fb09d240fc22283750d8d13a617784e884cb22cc1198e9d114220ac40688c30eae378c1f182bd1c2618ac03d83730482039c0a882651ebd1d5e3a589a314921dcc20083ff231e1254199814719ad122e1f1807b0bf50d6e378875b0e4e2e641988401011e098c130821505de20fc6a38c5484bb346c8ac849483ef08bc37886a722021d6c393894b066a100404f809d129a2d642c28b788337007446188b311a223bc4158859101a184c6af89db08ae118423287df0fc605245f386ad17320f841f18233045e22840cd88e7175e0c64135826910ee109c010814706ce0f2424d419b93b61f8c5cc87df17ce1f64152861319620c7c2ec86710d5e1d0c48a8b7d079e126c0a38145010503065f383e2803b0d6c22b84290182007441388bf1012214446688af033623b40fb848b11e629cc63b87ed0fd61fc43f98a510e0a2e643448d3d07fe3c6468d808f0626277444e809d0416238c7d888890f6e19d415086968417390433a86930da60a8408c885683ef115c23f8481107e07d46a28851104e23c47ac87df0fc62f9c5288b9907c6100468d918f0926125403683cb028e32920cdc8cd117e22bc1ad84570b6e34dc478900513b611fc240866122221f7c3f187e50fce22745f38a5117321a2444482c307c60ffc24982231cc20e847b1401d8182179c1ad8457093a007445488a7115a066c45881f7116e160431f8527232a3e5445a41f786b6115c5dd820b1125066e8db819a803b030424e835b03ee1d5c12e860d091629cc22b88bd119623944758c770fda294469e808f13ba007467b425d86b6127422b866722f23b2412e8c1f15ae36b260fd0f50bd6179c662880f10ba20b447f88a3183e3bda3abc1f71a8a0d6c240847f093a115c66f88cf1196234c1098e0f054a1f9444b8cc70d12220c63982770eae10944364cdf99be3ad47078cc511461a1c8c44cc5894212742f382a50c461f7c3f18be714a22e641f089c907c6375c200849300da39846624eb59d6a231266fc49d117a23a4426880719be07d441f4cdf8bce0a9431187df0fc62f9c5288b9907c610041ff918f00da2de20fbc49d06b6115c0fb8d3722f209742908ec9236a337a764d19f11a5337e24e825d0bd6179c87a8521230e203c42e882d11fe228c63b8c1f9a9e3fd43f6425d91d2374447541f786b611fc2409091222219843f381f7234620fa0fbc49d0bd623a444d88872102) (ReplayFast.packedGroup 6 0x12446de8bf69eb7089c415880d134632c48d6871b0dce1bf40ab8ac702b23d6a064c46108ca03228d9c7c30f9a268c3448cb1235b397c5fb501788c211942fa87c30f821f344d1892314921a244e48dd71cbe311448a8aaf158e405a8c4c2a10602072c14350178d321ad40418b2697ef3114785867305420c02557c5f50f9a1a243e48bbd0f86268c45888ad0a0a32c469f8673155e153c57240c980ae16cc10a8efd05da0b0426581f500a613d44ae833109ee062473b85f1002603243e187cd13461a245fb88931072226c58089151962397470cc2a10ce52fde2f887cd0d121f0449187c913b21f0c4d18013013a026472f8c450096245435186e10d22006c5fb8c9702fa405c69d4bf7988a22b443f8cb1202e19ca21ec47f1e0a085421e8e191e0a0bb4450903f116616cc57a88f50422194c0fa83ff0eba1d845288bbd0d121dd468d91790a82462427b862717ee223221ec43d0be9120623f8f0505da084410a82c115ea16cc81f84cb07b207d431b88c31082207c45388c1112a3bf445e85f5174a12043e0846508c2248c351804b192e1b7c3d0817d0b263a92240c90b087b386421e447f88fe12048d6883ea33f16145ac44e5854a13928c0c0130d410e3e28e85aa83a307441c78cd19362084a1c7c5b703ea0e3c88b919f002e0cd419985f50f861f043e589a3139a248c5cc89c919a246ca1c7c81d107a22bc2fa87c30f9646044d18b99066a0f848c784930cfe458c1c741d1917223144538895054a184c86585f5045e45143e187c10f9a27343828a490d120744144828b13d604428d9cf2b235f276c45151a39172240c8d188a681cf159407351ad8b5e120423f8aa90882151a8d4c7ff115e22a444983ff0802027487e51a39082200444a90cb045e17e43e0892304a2027404f8b791e6d467e8c085f4a313147c2d54bf79056203411387b715560a848a48d9717ed461e55582a11b2d46162a491489ebb229c7ae88c4a3031f0c3e089cd14920ffc1094a7f8dfa29441278a7f07fd45e6029805712ba305a6a5cd4b0e3d45de7e385f29f87062c7e151758a12222a84cd09911c945ae0ac907697032e0451951678b5e1d328b2c26510ed458e1c084928313147c0c4515d8a6a00841b0515b8aba01ac26151598db63b6a89ec69f1b99445e88b88aea25709ac130494f959a253c7da512584ea0e5a88bcd6911e1444e47b850511d1444647b8af1111d44262d9874ca20319ac32a4e079146234c44788b51c0e21e2869d17710d143460a28302856341dc15881e3053542fe0a38870a17b0b0c703ce07140133863308ce0a12f425c47b50af8b3a256a84cd0c9156e21c276cced904cd304e5ef89f090773334178883b1825425e43a889f119e22c471ece0718e535ae2118e3c93ff25044ff8d6aa123107c8d6508b8a4e25da2d5c5ab031141f62d49166a0eb062c1388c0516bd413e2d58546a09b22c464b889e9eaf09e43dc414b84ee3d5a081c103029540fe1748f04a0634324180502ba15e2302802c15305353fd616788a29fcf0f041e284ea9f4723e44488b4711d50a36146839b1f2b0dd42d489609eff0efc1dd8ae2851b0e6c28d828d0736257407281c70536458c82e80330a8925765f9883b12ba13b2146c28d073616a46484f7d9dc620fa146c39b051a32442d5883e9eaf18241a681ae9e8309c45af4f3d919623ac82483fe97e713c45f984ea8d0b16a43424f2f8cce2bea773c3bf077613aa0c3c271030d3a0e74188789d9314045784eb582ee160459944158c1e10520fbc1f711993a0e439887505f621c20dcc8a5037222723adc8a3113e21f43ad86249c2f02341214e0f91f2152c4754db7807600e42be4d7d900e2094426892a9a8f2cc463a4d459eb223c2693cb0b1d8133de45a888f21e6228a66fd15b0535335e2968a4a998b17942ed820d04550e3e3a483ce86cb0d941b1838f07a932de86888b0994b226c8798886993b09e452e4c71859e0942635d13d11e131663338c558832284a604c271181130361388c0c830f0b8c0c3439b87b60e6a5bdc61d0c1e2dec88e4a8f81522a3a599cb330c812f0e0a98296958b23ac8838ad2873717bc00e828507351e660b6904c87370e6c46a88cd0bde00745e18ac511960e8c3cc4ad5859e183c61f8a55122a453433987e5028a0ab456a4c1f97ce1ab41f082311d052f0e69b8bc2980f23ac44d9049162221c2600c6610fcd2fa67538ab6977708c433a475b98022d1a1cdc5ef003a0e6c1d1c1c70eb640c42cc883f01ca0a6c1d18f4287a718fc30783d28eb7166c0e2903087a71d6c451439b8bde007414285ef003a071c5e186670736055c1e9904f032a085410b8bea87a709dc3058a02836b06d445f439b8bde00745dd8bc30cce071c0ac816102ca413c1cd83d30a92440c1c689610afe31c422280e51d12304414f82350c0a13dc5f486250fbe1f645ef899b15a623cc4b288ea97d3443447f4bc3838e0ad47a6829b01c62474345907d073520562a488148ae315c45ff4bbb958a17bc142801c96fb05a47e84ac5958a2c7e290917e958b17bc562801c95af3d0c7a2823f02de021401f4ac582d2071c88b85690ace0f4a0f7c4c703de130a55fccd109260e94539cf3d0b2126a66cb878985960884183475b91fe412c7974757866644923a7cb991de51b1e1f083190cdf)))) (q (q (ReplayFast.packedGroup 6 0x1f043e689a314921a2465886bb09da13ac19883ff08c220e43fe881b021e397c78583070602051c14f8b3910cd1aee18b847f136e0a1471c82c101920bc477883730df2227c44d85050be21f343448893021e1aec23f80c9050a0bc477883d9152e26dc61582c10a3e3ac423f89b707b22c044ef829f16711aee28285f10f8229243fe881b06620ffc201851f08c221f48d98a050d7636e405046f98bea1f044918aaf09da1be40b88c971cf52abe2fa87cd0d121f0452489230f922ef423f89b709ee2abc117893704a205c404e84f506620ffc28f9017186605cc620830711163c1624885c8955f17d43e08923021e2abc758817104aa026473dce1310d22ce63d681510c6a3c341214aaf8bea1f0c4d188ad196222c427b87cd0d1231143e08a4918d6397c4e487c913b20cc41ff84030a3e118404c809d10fe3c2c80b8aaf02e61a3c59c431788fe38e4064828505e23bc41b4810f058226dc1ec88011082207c4538895045e39ec22a8343117e240c2fc87c30f82248c49b82511d5a05e404e91a316f2118441d894d09a60c5c18c91a7095d3bc63d6905c9cf70bc40948cb307b22254453822f0bea1f044919191126e05c427a84ed06960d3c0638085123a1eb48a44e3988fe196a428c5f10f8229244c987c31346272449187cb0de6325c41d817909ae39ec1ff46f385860b2c48a86a300961cf437940df9346272442888af113a43fc47189a31cbe1c146588e51045e094404e86771be21b5406f918899d70da44008841117e229c4818895058608bc2fc87c30f82248c64b8ead04a205e404e91a316f2118471c84a1062e0c6467584ae9723196c5c886569be31a5c3498675147a02746f849419cbe27344d18cb11c460c7c33e86970d6a2e141288941013a020a66cce6319b1313e0b68c4f21b539de0b682750479264e19a89929cc337744e485c50b8639847854e4b82f22d626f4c159033936f6052912a98d7005c0098403104128f634f866d013a3bc24c9c46107fd254600b80131cee2082240d081113507460e888f522ea23920e8c9931bd22232064c47f07b203241cd851b22f1032606481d107b623421afc8bf159a22f20e8d19b03a203241ed8cd084233b6c12741d187b611fc4a881d12336120448083d90b5e0d7c06488b9119e22a444b88cb119a17c411782c30f861f043e68a0b12461a24108824e895f2a5c615843d1c960d72108c2c3093a2114401805300ae2aa485c8f610a9203bc5f88ae506423a348ac869683a311fc4a885af06be466c0648f0522f2085410884f51ec215040778549067e13dc0fa88031042233c45488970be2147c3e487cd11062ef434487b7044e461c5fa40c987b20fec25780c923360072064c4af07b2032423f919b08aa07448b791670bea1f0c4d18f96823304648c4428f82b205b414741d1895e11fc8cd83fb07b203240fa8637085246a463585b70b4a0d7c0e891171b7a0dbe1b784fb0ab735a4456436f8be21f0c4e6907b0be21f0c4d183e1063e0c841f187c11492375c232846113921f2c5cc89230f92252c4e689db1c4620f4449855b0cfe1a8c03f8741170a0dbc51e4dbd90ba203c41688b511d2228c230846509f629cc41d4c6ba35212bc23f919b019207d448085f10f86268c4e689c918d616bc1af8dbd218239747ec85f10f8229246eb87cb17321f244a587c3139a282c24e912d12ea0a94711918f107a24aa6dec9010be21f045248dd70f86273463587c9129623dc42e88b511d2228c24e902312ea24543e189a3139236f28d4d19b07b203248b7c8c51ad2229a8b3c0c908fe459a884c5f10f86268c4e48e5d0d2607740ec8ae4a07f39e412684dea047119473644af819211fc8848f05042a2a621fec8c5114e22542fa822f1a661f0a064c47f12a203221b7c465093a0ff404e84df06de2462064c0c90903014c02b85af0aca42e2064c48101920fec1ec919b003a07d423f89010be21f0c3e089a3124629244e48dd70b5e0d7c257885511da22c444f822f126e39ec0c483fe895f0f641fd80c92336007448085f10f962e648a7842903ea0f641fd80c90902466c23f8455003a24042d7835f0c6e187481185f10f8229246eb87c3134627243e6868912461f2c257846508c2012c33f86a30e821bcc73d889b1962196c1608f5a9cf711841618f2b000a405a379c9a3139222b444986f3093a32c48b78e9b170a2de41b7c31f06dd12be0fa83d907f60324240801d08fe16bc1af85f10f8229246eb87c3134627243e58b9912461f245de8a0b08aa0ffc68d91a906620ccc19a8f2b11361274658918f122a3c2c339854f095e1dec2e5831910fa0f2473d50238be21f045248dd70f9a1a2449187c9177a1f0c4d18851115e238c44e8cb1058608bc563893704a221cc0b8809f013a405c1ff8f5b07960ebc70485c91112086c00f8275035d3d6e4e491ad122936f616191b2890311fc24089518b4a254241dc5f90f921f044a589230eae3caa240c3d911860324481919b114e11fc22a88bf07f6014c2f887c10b5e248c1af919121963ab400f865b04ea20ea21ecc2b204506261998335129a1002064c47f1e0a40fc2408af5087a032445988f508c211940fa882b10b21a8c348891500ae16cc10a8efd11ce0bb4450880d04220b04029895d09ee062444682271eb61c643d383071cc6) (q (ReplayFast.packedGroup 6 0x59e0528166936f17c447d495988b225624c9c1f711a9087e10f82c51b7525663e187c10f96268c5248b9907c23b5c24983191d8d250603880fb125124de5f28ae486a305a46d740cf811609e42118fad019d08363d684c1041a0d442ed47ada31a1302380c17712b22cd2230c8a510f6051c04c8861105e34dc47c87ad10a222dc56386870e021bf42308465140e1c6c05e87891402401a428c3d9051907c611f8f45011607c401f47ad858233544f382b5051a038c2238fce8de70fec37946f987f60a34379cc9916211ba6325864d02711aee08a811304a11a2e08391608ac7158c0f085dc897305bc2614317982e0bb418b44af8a261f120f9cf9f03e511fe592824083e713fc2fa87c11492248c3e4894b0f8627346e481f2887b0b9c32b42d58eae0c920f9c9cd1d9a1a5c0f98b850bd60ccc81f428582d207ba116ca6d049d07ce66484a11be2012484d40c98b4a3482052c3d908fe0324052839b0b4e07cc6748285062e0f6c116428587b20cf41cd422d814a07cc1ec839b0a1e169c146847f182e13b41168151098a0c640aa85410a920b04857828514de425c16a843b9eba0f843a58be712461f7c1098e530c3e3b047c38892845b0f64052839b0b4e07cc287818509d907ce1ec80a5051a032423f839b182e169c14290af08760bc428d84ed045a41741b9815502a215042be803903e61a2a116c22d221d10ee60b831705de0dd462b90ab20f9109e46288a7112a230444082a51d52103a12bc25711590ff628e8ae685ab22d48548e06851f4224345428587b202941cd847f17c1095e5a3887e833733cc04140a587b60292070c8c51182244c45e40df916222b448988b4814b0f6414280a5003a169c06f83750a8e055477240df850a11fc1ec80a5003a305c16085a70ca622cc0648317114208bc06f88fb0cd634cc28b86fb14f5037e18b88a1182e20fc09781290b4e22cc4688ef106e6384c3d69149123a043403d808522c90296142847f014a03842d686530cd60dd42d680550a8e303c0a9908901bd038623f819b01c104661178757147a19b40bc82d5013a095a070c0e107b20294142847f19a245bc1fe8455222e0a3c2148118851f445c2fa87c30f92268c4ec83e10632362426288b109fe0a3a1fec0a501c211fc2d386530cd614348ad40e188fe03840cdc0a520b22e42070c3d9014a0a140648429033603821b7c5851c95038666880e1222d0a1e117905281c345bc07081198bea1f0c3e087cd13462734382892314921a244e491af18d6264c811822f058624dc6228e5f04a205e448a809d0da2046469d40e18ffe207441e88b5112620fc45685f5021e13ec24e87c30f821f2c3a989cd14922e641908e231326038416589150d3e19cc8848d1b1cfa0dba0cdc3d9014a0a1423f8c170b4e194c160866b07fa334428b84ed02e203842fa87c30f8227344918c97235d03863ff881d107a22d444988ad0bea1f0c3e087cd164e268c491868912820f82052c285014a0dd42d68055222a151c374815301bf3be482a40a583360f6406f847f136e233c06480e1062e233448487c9129613fc41f82ef0cb615fc1428455119612745ac84d902e20cc4052826681c3066c14280df112e032441f83d908fe26dc46788cb0a0a17c43e487c10f9a2ef44918689084e115414382c11e1e0d0c25780e11de10a1e06f88cb08fe0a1444b83d9136e233c28285f10f922ef43e089230f9a1a2421384550f861c14454822f058624dc7878171068612bc32d8161216e055c22281b30a7203445748286884f26dc4678505115208bc4108803182e169c160893702e213b428f88830f6e089c0b982a119b21eb48c285ca81c3193474e40df88fe037c21e84b901c20dcc29b843a81c3038485b8444814b029421386bb18562a5c1ae46bba16e439a25cc0c9107d10ee21d906281c30384858891d0a8910f623f90590cb50c5e63c8c1681bf11fc4db828507b2032418b85a708aa037c2b28d390982054c18c83430bea151441f87c3021e268c1f08cea81bf11fc4db83170b4e24040648285087a25442f887c114921f244a5857f0c6e10a406f8839113a227c4498f291136264c5ac810f093a12e416281f90f9a1a242a787c3134632c43e4894b0eae1f045248993139246cc72f89291a860f8a25cc5f10f86268c44d8cb1021e227c41c89c912a21f3434489150d461a7c36f910902f6089c75283090a9e051433940df8c3a17c43e189a3139212e43e08a4920461f3434489230586311442880de897317c43e08a492046248c3e4894b0f961f0c41e88af115a264c3ab8b590de624641188bac887b0f642f887c91296169c2bf88011082207c4538895117e22f45cb84d9066a20ea18bc28508fe38e418b84b908aa0d0c8d5828508fe115406482f11de2043c16089b707b224042f889510f861f243e087cd1346276452486890d7620e444e889f1126226c4c98cb1095e10f443e80191eb6089c0ba81a08d7710a431b83d9050a11fc4db890101920bc42f887c3134627243e686890f82292449187c913b2254422a8ef1021e0b0430e8e5f188a1aec42880c905e2043c21480de8d77240445788b1115a264c6588f0b095e10f443f801902ee068225cc6bb0aca46ac25c8e4c8d770c5c23f8e3901920a141788ef106e60b044db86f9113e226c28285f10f86) (ReplayFast.packedGroup 6 0x193c1304ea984ee084a675cea91a660e6c79c8ea91a660e6c6d78ceb0cce2f62754c3d71b5d3a7621180369b5f36bc4694e7b9e4e22d411788a29c5b02041f1411b8c2a046c31f4b61842609b43e7410384f22d846858129020512fe0b684bf00420d9a1fbc395048642241fb84509c33229446a887b0d0e22da6e7cc631e6a348a4e7c9cf0be1346642480a510c100164e689a30c223a3c30f83e103ba03ec1c2867d00621ad43988083000a01c47d24d038c220014037919d085e0ea61d4836c991b18446464cdb88c61164646c8a5014a226260cc14501ea0c224ffcd030fe1178e44e88a50b02145622e86150c7d082630e821304ee09b41048457215e367c67543ed914a22dc11789fe84130fb430e821304ee09b4104851519d60f5c46a451584120294330851508f6232228ac5150412178c716859d183129ae09b883e8bc70fb4109827910f61e74436420987da084c13c82770a2a29ac43d86610b3a32343ef87e314a22e641ff849306620f2427790150412178a646c21304f20fb443d80a510de167428a8c1997f6198460e8549096a0d242ed4a6b87f60fb4109827704da14540a384950ee627344ed8a6b114a224c330859d176e346432a4a6b8eea29447b28c8c87db1874109827704da18dc67583ed0c6e367a1f6c21304da183c13c83ed10ce051c24a8771133629aa1f6c637042609b466d82770c3a33ac30782790a2a0fb4311829f14d61fb437e859509da05c460c8c3317fd306628a84ed02a2090c0458c1894d7190c31f8a6b18e9336e109827704da187431b83d719d5301e22e8dd088131f644cd8c748427373c67082130812106464c440987b61022560c2a31c3110267ab8ac119c2084c825840919b6118c45b89db139a1bec6034cdb95823384109904b0812336a690cd7710d9301e67087bb04261024231887b116e2b1c7af88a48813084c3dd8ce11b9e0a342048c9896cf23fc22e88de84271eec6e78c070426102445c42139b9e3384603821308322352109c5151582301c5b389a317ce1dcc3ef8d21042632746934d219b9e2b046038e7b0c1e2f9c3ef8623053e08fc69084098a2a102425a4d2193461dcc6908c2a96cf373c5608c071cf6183c74e83e300f608fc7ab829f16ce30aa74ec4191b9d39ee20c88d2980f3d5c6034e4d8fae1d62690c085183316546414c078a2a1be46708ac10f76306469083fb1c9a2294433860f180d393628a8e4b832238e6602825e9c0f05447004d2190f2228c0a384950eea29441ff833115c130661fd8c191a4221e260ccc19162221ea60cc60f1832016c4358db99b3a1faa6d7c8791a42228a4ffcc33114a23fc46a887b13fe22da6a1c4631833306402d4d2191fe412c7dd4d1992b6405417583b7091133ce3618a1593362a4a3e7c7cf19d6106450a4ceb8a2a1f3c64e80211a323c7c6998ceb10f6051c67989db0c3e22dc2a48595134d33ce3f18b991a86126a675c515193a33ac433886f08ba2a4c6798fd699d7145464e86f9028e34845f08899092a1dcc4e687630c3e10ac2a48cea9a43051c0108daf1a4222ea6d7c2cf028e34dc54989f30c82208c40288d71092350c24d87730efa2734344861f1c460c1c2aa81fd15a9350e1e48b3e9a6f1fb43f587f10fe62f9c4e68b990d122724766861f092a126c8a7830707062bcc22e846708d21a4c4118fdb110934ce43c88a311fe237c0a38d2188ba2e745494d1987b61f3a679c7eb0a921d8c2158ceb8b2a35fa3e7cceb0f9e28267ab886c8f9f1f3c1468c99141233ac78f8d1919e63d5c4334d199eae21ea679ca570fda294428a8fc099d71f3c14686f914123c7c64c8c07828e12543b8899b180e235466aca55112d301e0a380b5092a1dc44cd8773139a1dd45f38c071622206c3fe8839112a229445184751962388c7378a289413198c79682b50c62282453fd089020240123e7c5151eae1f3c69b8a7f193230cc66a88a91622224a66accb91932335446a8897045e29543f685950dfa08b266ac1470d0e22945ce8e2494ff3264619886710f621a44368c9f045e295c3f6859514fd1f3e37c8f5719aa21ec434886d0f9e21e266acf5d186633546038ceb11fe229445b8c6d18e608bc724871899d741a42318a290fda1fac52889cd20a22bf48d74cd599aa234a66dc86d19ab23546bb88a894a7118c5298a2899a3152461c4c799ea6228a62bc29b052e04bc7444c3399aa43d485d4bff992e421412a4a7d8fd2232221dc2cf11310f4e21d8bff00f6023453e83d308ae111464d43d39faa0f4a53ec87911460b3c82588d314fa3e243614bff848641dc14f90e30fd61fcc4e6868917f22ffa37cc1691a3110ee18c88ff114a235443d86f919aa10ea615cb0b10d9303e87a8c9697ff21e456d88b497cb3c7c47f91730c7d2f8622e8898972f2c2c43c4b8582c634e22b6c6310c6615b45684b458a9a2d1259cc16f007d2c960c58970833325942e281d30332404a580c0331d9d2abe28e86048f7f2abc47b8611094a09cc22c8b011c3e336c0448423053e090431181510fb2097c3918667085619341b487be96030fec574c42907b92abe1fd8429152f109453283dd14f7387c044862b1c260c9c1fc4a6d8a3a41d2350c67f0e7210041ff86a1000a0ce251ec03f13ae2ffa247c8d31502237a244c489014a123a4efc39908a1))) (q (ReplayFast.packedGroup 6 0x12d42449189877a25828c3c65d0c053eb628d833f144213c42bf8fac950709cc0548a8292bb04dc4ae4e33811238ca8c2c41f16d9336e66d8896a2f309ec5574b8989322e2457e5175842a06528b7ce81189d459e1b4908ca01708647904f4987b63c8480c8b931f36304277bcef711e13a0e741887a9c6f154c1558e369c4f120c7134f219552313a71fc5ad0b5e20fa708d05906822b8a662c07b20dd25c60c2897092b72c1c2d38bab026e12247ad83c115c5030603d80c08f5b0b0c70846638abe15022f2c45d117507ae296855f03d5169616488aa896b195409b8652872320fc24485a512b50d2609b865483d7198c31786310216180c1c8803f03d6179420f8349096a33fa1c8c663007a0e443f38cc4841b1eb410684c299f30a7c7a48e8e8ae3148c2b84b3f88da31da4ffc2c5058e0a8480540e78aca345407383f693bf0b247878cf91b751e0e31989df0c610d964ff8c7683db27846138783107d06c613b816d095e06c40f6816d1c7d02b679083650826015405643b98832149c59f833f1af60ee41b24f339e6610ba8b2d0f311b1456e09b8488970b14a45c2436386c621ea8acc2bd13ad40762948ae699ff18bc67f8630834b069480e420d841a07a411551498456177a852c08512cf09ac11f43f787ee18d22bdc5651e0e25f44b3810b214912e62bd84b8a27b10646bd833f0b620d9289ac3c5091144b62908dac96732ce411e4ffd84f23ff2895c4590d0d445682e88f29d4f3a9c184510f838e13046fb8efb1e8d16662cc859b107d442651f90e787360f7251fc2731a16173451f8102a183423426341278252049c13350bb8cce1812793c4f90b0644d42e14e8180aa3c9a18ec671063a19ca708c22f1c22325a6fbc541077e151262ec5a918b9289e5138057038a0a5c10c8c4f87b629ae2a08547071a0dda513ca6b047a08fc0a98a27053529ae13681c7052e0a6c858812f1bee20fc24185ad13c217fc20983bb0a8d289e1eb808c943f194c32a878714d528764f88a27051d1fa61ff840308b21fa24c2c2e31d0113be02a805705ed0d8e113814711c2326465c84950ee61df43b18689085e2adc1408a0082d714cc13b860502d63edc463416b84ee302c46a81e707be05ac64c839b0f72052c230416b84ee302c1ef866311f2079c299816b073623cc47091b110f638640a38c4f092a23ac3ba84f917ce0d8c1f0416b8f72302c0f38e190297084c7ab8533143e403c0c58a03026605ac17b8eaf0432052c277436394a2198c32e836304ee23e42148c0b119e34f48d8808f19da21d413081470582125450e898486c7127432e8caf04ee2f9c1f1831f001e10a41b190c1197242ea860c82f0d5a01c433a50bb83ce22da1b1cbe707c601ec43083210632003c5288bdf181623541ff833106c6109443d82410102056454d869686c714cc6048363003e2fb2657c49d063e0c840078b2d0c2a16043b586ad227e18fc3f58763085e10ac03b83a7195d066627c854f033142de1388c0aa1630a6c14b812f05f13f4e2c08efe944b28948328a250cae3f4c242883e96ef11745bb50af88d244f25f2cbe511e10b662c682d90c8137966f28c1c881b0cac2064a5f94be23ea0b7ce21098613040b7832d007d144e2898396a157169c5e68eb0a0fb41f446b5075871a034c83a50a98c3e23fa2e3c7ab0b8d426e475845d11ad3c967928806a10b1f543105081993e18fa83ec50511b541d629b84eaa0d326c460e505d8a3206144c345a1831614644c3459f8b42167c41f505588da237a829c33d18fd40fe30b861911aa405e05288c8a00f22bc44e8ac710e54016438850710c93f6e46b850711093f664748507111d3f0e45e850511813f064d6885a9f7722a411788969f7309ac6854fad82e22cca6a0c59d1a810bb617682ef1f8620fa7d2c52b22493e2604a82cd04a13e1e31f82030c8529c62958a3a872b159431784c1072a29c27b2c89f113613e444e4f5d906220d430588589ce3232c73888ac9eb7333432a83c50cad05360a6810c9e4f015c17c49858c8e26143214bd784da08fa147c2270a0e06720f3cf53056a0a3c0f38ef5047d0e4e4398bd711e5079e0f3828f051a19747a982b504da0e4c1218ef5811a36d25ebc8cd1df222724c2c6150b02236a1c9c2b502a63d3414d8c5717ae04bc01d82f90a8e015c1bb428f838e079c1478a470cc6197415a8f4d1e4e0a6c097826d1e6a17f42ff8c5705f2261402b839307ae13b45a1428f856a3d6c77a828f037e2b420f3c2b50c66079c7adc4470519079e15a86310c663bd40f38ad1051f054c1474f53856a09e411f823d1c3a0a34042815317ad3cb60748cdf05f20a625ebc2b517ad3ca61f188ba97af2f5c7a64f278ad607c2790cc9506c939d64cd87231ce9040e64e841d020602a41a784129e1f117463b4f0da2c60f826eace2f061a0c9255fc585157d369e0ac8b4c973f1f0449181770f92252c28184db0bd6094c127811f094213844ec8099013a2de43368dd51b4d215e219837f0c3d073e236842b173e0ffa0dbc29110ae073c0db4cfd9d8a11b467e4ef981323c847dc8d3c9de311645884b2b96562a4a25ac4b507351b1629086c49dcb1bf438d8306978318542368581178218fa55fc7cb1732124c24a87c30ec62afc48a83cd0da21cf40788ecf86da10b2763c273199e) (q (ReplayFast.packedGroup 6 0x23dc27f85490be21f243e58bbd173206241ae87530b8615fc8b9874d08ae458a21ad1730afe44020c4c5650aba23dc1b388fb11e213fc39488c50be21f044cd87c9177a007471080ef0a9227e421a85c50afe06241609100831315942ae88f706ce23ec47884ff0f922ef42a485c50f9a1a240c4830112f215fc2b2836711f6007446f855d11ee23c427f84d70ad212fa26bc8f109ae24924bcc55d0aca19ac0f644358aba159471080ef003a23ec47b88df10ba20b440784350b063c2c22f85650aba25e447b4abf88be395a21ac5650aba23dc42e882d101e388407784a50a9223ec00e88df044a1a5c21a8f0b08be15942ae88f710ba20b44078e2101de12942a488fb003a237c1128697086a3c2c4bcc4ff0be21f2c5cc8e56886b13fc2f887c9177a170c39687c30ec63e3c1cf83a1132e179c2508435064a19d4037897893f323dc27f88df10ba20b44078f1f11fe45cc4fc89831fda17122b4c29f0aca007446f85690ace135c0b18fee89af1f0449187c9129622d430c816d1fe2228c73d8f8509ae134c859472987ae06221aec3810ea506262b2836711f6062443c801d0aba23dc47884ff207a28620c4c35d048e15941b388fb003a40f42ae88df11a623dc47884ff10ba20b44078e2101de15242fc87c11336248c5248a931dae25b475c9023066606247958e7b0e52021c210832b07f200cc53f472991be1f045248ed7066625b43e48bbd0f86268c42e882d118a2afc730435d8aca0d9c47d801d207a157405a88df11a623dc47884ff094a228c1ae88c50be21f0c3e087cb0ea6268c5248b9922c63c2419283e31d7235548c78d570e510d761b3855d0aca19ac2a48e21003a40f45bd916d010e0d742bf865505de12241de854702a641fa1aec8d311ee23ec47884ff1c1617c43e08e0d1e6e0f241988421065614ac1ae4e0b9c1644425bdc8f711f623c478f8b7a9cdb11bc736504588b221ba81ec8df08b2234a5f2cb6717c93fd631f8c7720e53fb61698f0a9fcb040c43a4eb5910a3ad446c4f539fea23fa7a2c66721153cb6466850111053bde64285fb8bf620fa763c14710f135ce3ef86e7162932561e988ce96870b0c59d44bb85862cec4324427918a1f5421343d591ee22c443a90cd1676236a1e9c89711a623346b988a886cf0f4c2b38fb109760d9c7a183d5097f05a45be8c9120d606521eac5af0b5a14e441f82eb052d0d9e2938fb114de12ec1e9801d0ace15942ae83d5097e0b0466683670832107c1ee4367804215245a1836707ae0c6464a83e11b63231445d88a7167621aa64ac74b17ce248c3ef8d450fba33da25fc55d0ace0f4c25d8baf07aa3ec45378021003a12fc76385ff192a36c2763c603211610641ee4db18bfe192c5a184851e4112fe7d88a6f09760f4c32b865b0bfe16bc29c84bf032a055a1eac3d5076e333480143d387a612ee13684bb236936662368fe4996b14045fa43d387a6159c7a181c702d2304483590b094c323b445788d9111221cc4efc22713bd24d622e88d887a7159400e855d0a923ec41e984bb1f6242ec1e9cf1f04da30cc49a83d30c3e29843ef87e50dfa1a2465b8581115e227420788888a6f23fc45a88a322f6234a1e9c8f119ee2cc477b401d803a469c891801d07b2143c1ed80a50aca15740a48e210ace15243338b8d0c0636b40b49089098a0d14674857f0a6e0f4a00eccb5003a05a40c881570a723bf200ec3db0aca029489181490aba007447b88ff11f6412c692ca0d11e100761ed80a50aca448c0a485490d2a0f6400e4cb5996a0294891854907b6349447e88b3207a360a692c549014a159489181490d2932d60528565224623fc47d88b511463f041ed904a93f323fc47b917313f12f0e3338d248b5716ac34249f993f219025bdca0d11fd05260a48c6d116929ce5c9901912c11a16342883e92670fec22c8933208927f647b861113fa24ce05288da8f7f022483f41f79b321fb2081d1b111163d5c4768a6f11ca13f47a987bf113e24cc16582cd058207dc05288db020605dc13c8a731d1e0a7c5e1823c94e718dc42a88290fbe2cb45ac8a33075e29ca499cf5303ee029446d86110f7e227c081888b084a3d5c47688551052202c13c8a6f0c12239427b8b7b1e863d147fe893296f7029401d8379123e0a7c11e893382a63fb248fc49d02ee188c3ef87e517be2cb43448b13166a28cc1818301075e05146d841f794de1efc1a98f530c3a27f447c888b1eae23b444f817702062154414880b11ca127427e87930b16163413c91a711b624cc0fb83d7123e2dec14f823d1ffa054c796805321612dee5bd862308e61f7c60f86a29267127475f8cb50fda08c437e8b2d04aa43f451947bf80a223940818f530c3a3d5c3df88cf234e24ca3dfc273084a3ee41738b6c8207468c47c80a511b646a402888e50f7e233c0548ec7020546a67ab8cb70df627348d188f9014a236c7a988b1054a3f228d3c3d90735468e7a982790c6e18747dfc42516d93d4e7ab88f72346233c7df888b169232747a9865d116228fc47c8617113e08bc8d3845708ba115446d51a791f223b444f835322362cc449f51a391ee44661fd84251eae23b45378f5314ce2394458865d093a23e4822861718ee1fac53d839b223224ce3df88da856f15b415b893315a218ba8cdc2bd047d46362d38bab12b6) (ReplayFast.packedGroup 6 0x1e7443481470f0222dc3da87750ee62f9c52889cd13521064454845920a22a1c32e8dac9353122c453879d10d20e6c45587b50eea2f9c3b989cd0e8e16dc0a38781116e032c29384a50c06197454347b589160e6c45587470b6e1e7443481470f0222dc06585270ffe20745d184950936180c22f865d116a1c443da875517ce1a243ef8ecd1d1e292c15589a911251ed6245839b11561e744348147114e125422c88a909360f24065852707c20c646e7478188ba2e743c0479d94de032a3a3c8b109160e6c45588a70f3a2a7a33cc527147519be2938a4a8917032c245841f0f6a0cac2938f351b21122e065832b0cdd10e677c88b7014a3bc445540f98cc23d42065c0cb1f6e10e2065c48b01963fac21c40cb8872107c33c886914ca19e443488b1115e22b443f84fd0916029445584390cba03e445a8893185e05dc3ef86e707ae2c5400c80ca8cf322c445788ad10fe13f424580a5115602d43a3865d01f222d44498c2f191e05dc33c47478872107c457848b142622c443f80b5115a13f405288ab112605dc2b688b5185e323c33cca1d0fc2056c0fc8dca8adb15b45808f06891730243a388ad091622dc21c8d4310fe349c457889302ee13f445488b708c607ac38887ff107a2cb48a58679013e02745bc8a329a87224c45481eb116a3a746a188689a4f22dc24581eb0e8e22a4388846322163026245843903d625be13691848cf322bc4498177116e30cc33c8c748e8f0f5c21c448b8916469c455448b915a22c445788b708ba18542c0863f0fda2cb43f78bbd0fe22e6445788b70b0213e468b87ff107a207424a8493028e05140a083cb10d23c2c8d885c510fe153c8a58d968873229c1cd88ab087222dc64f848b10d211740a384950ee2266c3a38ff48d17117427c8fd30fda2f9c65783e0891710e445b88af115a122c34591b110fe431c64e852d11611a2e2458439147e224a245c439116e22bc1cd8c9f115622b43ff881d115211b4212868b112609cc6048609141e21fc27b88b11fea160411387ed0fde1fc45968bbd1732452c86a85c91cae346c245468b915e229c1cd88ab087222dc2368c9f048e295434588b503d646c48b491188d1722dc45687ff107a320221cc39b1156229c21c88b50e2222bc456849d0ffe20f440e8d271a9219844588c8f22aa13e46fe87df0fc21f8c3f2831f165a2ef45cc8689174627d443f90d50d16089c2c28583112605dc55590ed12de28ca5d1c425083221a45d188a89a93181c3028425083214b443488a922aa051c22c8d489a4f10e41cd88ab114e22bc13b887f115a13f445a8711093a1ffc41e881d04f209b4434889302ee3cac3ba87df1a4e1e748aa4439914e22bc45681eb116219743ff883d103a2bec533887f10d2051c113843917be2f9c65883e307c2020403e831f1dde153c71544398e361dd4183843909293cae5f386e7183e32c41f18ed301021a5a55ec4230c1113562f584d504a51e0664f845d1fe91c4645a8149014a1f5212bc3b103fa1a7a07cc0a5115a22c427c8197044e03e438888b5191e1f5412b8c030f520a7c5ef89fb13e237bc0ac8acf11651c464588227032e18dc12384f90ffe20f440e861d0cba22cc6f7813f0f921f2c3e6817102ea2ef4503868921aa172468b854f0796336438882c105fa1c3c12f826701f609ac04780b910d103e645885830b0a1a2c456849d103a20f445882470c6e22cc6f787cd0d121c443e58b990f8627342bf8227014a22ac3ff8c2f157a1e042a6854f0b721c3c07c8e631cd2125a55ec81d107a091c31b8def0f9a1a24388829f0f962e640ac823d04d621a4502814715791c461138cf506120454388468b8afe029445588ad0cba22d461787df17be27c41368159159e1a2c1204dcb814a22ac44982270ffe20744348c2f0fc21f945de868917ea050c6e54c2d883227d4010851b067e292c0564a9f87be07ac45a8209073622ac3a3c1eb116a18442db87ff107a082445787470e96268c5f387230ee61f7c594842b0926188c30f837f073e07746e9474783d622d41f0852d0c2216dc3a38a870fb21f8c3918b990856124c8b1830d073e0c9461683ce950f22b445a83e106321844543474783d622d41f083e307be18442db87ff107a32c418f87471d9a388c34986cf153e01243b187730fd6349c7b191a1130622da024c611085e10ac68180dd00920db23a3c8a70b6e1f7c3ec87e317ce1c8c5cc83e307c20c843ce842f085601bc0798e57092603741cf83cf0e8e1b523cec45d08b222dc3ce88a89e4f17d43e189cd13660e145fc4e61a286285c4954b2185a62c8270ac589227138362349130800b268c00283e29c171b840be4d858a0e089c5558e6319b21a7c5a28bf49aaf226c282889e9a6f197432a49298c1e34da105c0130415066689f8928805f00bc0cc414b9fe6052a660c6372235320617d8e1492831274793400b801625023c6c49d0f19303e1238c0e8f9f3aa43e74b7b845e361216cc61705b12d862ca8c8093f33aa45b0436f89f20dba4bcc3d91ebd1d362d3853e8e53029466045c38676106c20945698ad2098c0aa826120b2170c7108df68b8715a41318151047a15a41318151020e09022b4c3d70152217a277c4ef20160bda26bc413090b12142418f20897f24242f98503111506262b2836711f623c439488c50aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18940ac829f07b2231c87783e2865f097447c88ff0a9623ac2a985510a9223f4197836b081217c43e189a302ce130418c904082cf14440b3436b918e23ac47f88611022238478f836b081313dc28587c511210dae2f889d30ea61f0c15282ad13461d8c349869707c61b3c3968dd4865f23fc2a588eb0aa615442a488fd10c22044417832b1b6629c451d84c711e6224427b816702b2242411388e11e3e1f243e589d3177a27645cc82ad033a10fc0ba8e090796365c22f884684bb19a412e857b11d50976334825d0ada231a12ec8fd11f2141419788b71dba32e44708811105e17c43e187c90f821f2c3a989a30ec62ef44a58b99063e0f8c1b585eb045e08cc2ec88a5000e19c43578739157e09744708861105e326422c845b0882245420484d911e5110619b83a7075a10aa204c86110220cfc592819115c622442e6857f10f62bc40408b4486d723e447e832f116e3b7465c85050ea617c43e189a307c61f0452487c913b22ef43b184a50eca391424e84a911e60dac19f897111223e8c1138a8503390dae470881111aa326476b8d55062a10aa197c669018619a419782b7118e23f420488f911d614142f887c313460f8c220807b0f82248c3e48bbd0ec62384430882f06d601c403e806f0d56391443d842f093a0ad411f826b04ea117c22d88a51f463954696444181de0ad4623436b865e0adc475836b08820a7c2beca7f0f05110646385050be61f34344875310c2204441782b50f0604044f382c11d4238aa204c6690af50dae86f862e85e719f434b86d50cea0c347174139893e036c06a8d3f06d6245201cc3b906a2199c01c813908322f645a48a1319d606d46e981b91d0644741678147125104e601c83dc816310248aa40398cce0ee41cd828d0a363d5c5ec8a65212e0bcc7b6857f09da02c40aa818f179a15043428373088611042be81390072053a5f6c63f17da19027b6c3511cae366414680cb1866438c3f587f3139a1a2489482a52061395e6cc88791ea6228c469864101321fb467e86fd11be2b1c72b4f2ba29616341688f6c9ba7426c6c3845d16ce0bec46c4d999e3e0a340a44d8788ba236a69cc33f15c1304e43a889f158e233a5f6cd9908750ee6537802113160ee41ee8285803a0a124c5c3670a4e2ad24b5c3e10632124c4c583fe86c7149c69c856509820ca40a983be86a30d8c2938ab506c60d44293854906ce159400e8bc311fe3c7c010861f07721f7c46a8c9914a229945f644618a4e361c7a2435186c60d441b18a6f06c61be41cd88e103d623fc63688c70b6e149c43d8f97028e23fc430881113462f9c3b987df092a126c76686232152116c1558aef1ba50fb66098c2e86c70d8c1f68f57185a07ac10488fe87db0d8c7ab874706c63d5c37988d510a211841f6436386c60f5c4b5436391d623cc24e8363114a22440bb896b1f7e21ec27e8861102220bc463839b11c23fb406581e711fe3c7c79587df1d1e0a7c5134fbf883209e48d3901916d925ae4488363114a23cc0bb88eb093a25ac8d38fbf2033079c0658fed99721eb27dfc2791f7d25ae1b191a70de721ec46a86f311490d8e136896b06c623fc8c28b6d118e0e6c63684251b3a3264586887a86c725ac44881eb03ce23e40658fed083e10941cd83629fdb22440f380cb11aa09b447988611022181c7f68a7b07b2367c43d88e1028e125410fc7750efa29443448ed71daa3ae410f91269fdb079c06581eb11f222441cd910906c525ae136841916da079c51f83d709df3c8c4b58e01015613ba609cc130fbd31b67f68c6c935307ac47f88c7134627344ed89a9051a23847478f519ea20f8a805c1c7126236d21dfc5410a8a0efc1bb4b7f96fe17227f8d10711c53fbe2da82969fdb0a3478f4097812e024c48b42ed85da3d027c7cf8f1df92ace5288ab29f5f0bb48074e4d9c9a0ffa69bcbfd12ba34da7c7c32b1cd305442624ab3880239a45594e3384e62af21e0c3c117f925ce59089731f39033e13c8423019e38ca7b7d17311e1213e0548d0b038e16d42e19019109d3d8e28784c09ea301ec7a84f5f8cce0ff27a8c29f17ad3c562ca854094eb129464584fb222911be28f8a7488d711ac23786a2965f3f4c5978a309def147c5174eef8c2a161c2388b709d3b143c89e43f787ee131a671c45919c63ae2490c54f12413a2e329865505d2321272bc28d0195373e0e3916f1921372e07e8b008d4b16143524da98a3a28ba5bfcb7f1dfd17ee2d185fa987b0b4c61e4d49855a274a26cc4df040213626a1c26b1c39349e7b78622991f19845db82839c4e3bda089c4590f861f043e589cd14922e6431181dd0ec610045d08495229e1d94217811300ea1a4c1419020933b17d44ce8efe842709b41094c09966229e25d1c6d51c5d11de23b8fae96d71f7c3ec89fb133617d4321845d11b92c0609680e8908f124c24a8383108d10fe2c185b9087e36a2520ca410b163a2a239c47305a6190a21cc3311dad032e065843911262d2c43480cb0872224c4d480b5185a1d1a54fc0590ee52a1e32e895b88f6256a532c6671b5928761de915a8873287421c89a9185a032a21cca1d10d210e44544a1d9eae032a4d4c1eb116a082406547b582e2261a3cec2cd027a0c1a3a3c26d0322097c78a896a89172dac3c540cb8e8e16dc065852709160e6c45588a7094a) (q (ReplayFast.packedGroup 6 0x1dcc4e682771d52233c1cb8c2f1195011628e85a71b5213ac0128043014a21b443c886f0662147479c8ea91fca1fa43ac89cd185e21c41a681b080830104437861110f1010602088d3207a228c04c8b22808713ac1e08d36808317a430888c914fa226451b87e8804f237c45188791de2234a012c5a71b2900260118009002224aa011c56310b20a1401280270046217441e88450ac6216402e883500be018c30887771712125c41c87750ee62f9c4e68ff310823d4431140279062158c42c805d236220d2011c2850ac621640118025a34e2122011c4530ac6216402e88350046218432e90908047114c2b1885903d621540208043004a01140118027050a2d5402e883500c213e420f81ab1099018641e88450082010c01280450046009c1428b5500c2018c5e04453907a2114229856310b2079c142839b109207ac02e883500be3bc43c0883910c219747a744538ac621640f38285073621240f5805d00be1e042298f5c907b158c42c805d106a09dc4c4428580ba20d441e828500be018c4c488450eee12643ba877d14a21a2469e8c45011e0b3c7fc88389313017441a856318162162142c05d106a158c42c851d10c20a1442e865d15cd0a16430856310b220f46708284907b158c42c805d04ee20d2142c8551a32158c42c88610c22017441a851d0b4e0bb45108839108a3bc414288310a9645c442647af8c86191c2f48c428f4b05b411e45638ac617d23bbc45908c6346205eca1101791dbe134852b072d02ce0b0804e80bb017442c8041008600940228023004e02cc5aa85030be6158e2b187ca88c318740c48d1521ae039a229c65d10c1017602e885d08a6218432e80a50082010c01280450046009c0598b5503d62154280806100be018c230857f17fa115c3bb876f0a9233fc4aa853e8eef017442e845310c2173e32e856c88c3017442e8041008600940228023004e02cc5aa81eb10aa14046ee85630f5d114e02e885d03d6065c31b8453109a11841dc44538082010c01280450046009c0598b5500ba21740f588550b0214046ee87a513361ea4596849d14622cd40b8883903ce380441e82c10c2e190202ec041008600940228023004e02cc5aa85cf10aa140402e884510aa18740208043004a0114011802716aa114c4248d19014a0e6c17d8f451099114e030805f00c6184422c876f092e15242a58773109a149c33c80591081017622986e700ba173c42a8041008600940228023004e02cc5aa877710c20bec631884c80bb01040218025008a008c01380b316aa173c42a850100c2017413681a102ee20e23bbc6371a32173c42a914f0ee61ddc4e68bbd185e213422986e70b9e21540208043004a0114011802701662d5428085271312056469a44538b9e21540208043004a0114011802701662d54280806100be018c38d87750f5217242bf858110c2125c22b84530cb5262642a806100c6308c2e545cf8b9e464c622829f054a0b0441e87b510720b3c4308c8f0cc2195c32a86e522691ed67038ace8b9f1c7c2b1cb99229d12e62888cd31f1e173c6d9428596ca453a12ec085097228f2059c25d050a2164059884d0ac621542ae8d8906322ee44d988408ac70184031850b0f6a1f1c0ac87c909862ef45ed40b3850a2164059885d00c2018c6f785090f922ef42b18de710a9158e030828510b20174284825d0ac637ba142c0b310ba018402280430082009c0118063004a082442a8989050a35f42a585cb0f4e27348948c2f107a214442442858166217412e820905092626059885d04ba082442a8507109a0a164c48841050a21248a78611153d26267c785a708c11ed628587c7131234d2059c0b3109a09748ca43e98b2a19a2059c9b510b21ed442a850700c2017c0f3883d01660c1c8c982c9053e0fa468c40b384ba018402e871b0e3a1b9c5de80b287d3079c41e806100be018c4fb85490b961ea43d886e70d1234d4183815905860fa24fbc1e7107a017c03186310cba05ac22e82c9092e36ac62249b58f6a2154283825d00c2017448587c9177a2764059cddd016606823dac1eb10b2142412e806100ba17cc2b1c7c913b21ed40d042078a8217742b1820704550fa6567883884bb097428d885884bb009401380410086011401185111afa13dc1f487c913b209721f4c025004e01040218045004614446f78d7c84bb34d40ac825d0a2e2154121829f121627dc8c9425d89ee34d42888025004e01040218045004635f403d84f700ba017c2fb87c30f96268c50380bf10620224420825d095a0fa212ec4f700c2018c28b825d10a926a646f8c3b11a5263653a850511f11bce74b849486a3188c30f82ad0aaa1a6a0b5c6f302d626841a846f38a660d420b5c41f06a214cc20c842502d621ec4ae839b0de632645328b0b13521dca4aec9f91ebd245e415880d122d0df67f3895c862b0c3c21583ff06fa0c541d383251a120ce249bc68d0d1e1b3c339837f070a38bc1f349299b922d8c58a44418cce334a204c2a513a50dae709824300f626d2197c3cb08b6124a12ec5f1131a172a0b3c8fd11f20974197836b11d611040b3832b1362231c47f8c1d11c21d4c00e840882cf23ac47f816711f9110647588ff11fa0c640b3c5f50f86273460e88e102ce0074260436b91f2097419788ff11fa14142fa87c31346273460e88e1126e) (ReplayFast.packedGroup 6 0x2f1a0cfc81f002e20ac05d8819033e206c00a8011002637bc28487c30f8225fc4d1892302b20f841f18253095a01ec2f4822f103a3a445b9882c833f02ec40c805b1042005c4158001104e067c4128def002a005c41580bb1032004402d88210002209c0cf88250a121f244ec81a90a2e2c5441441a980023ea4413419f867e35ec28885b120222fca05ec319092d02ee02d882100024094413405b87f6005c41589bb18d5005e02d8a49002e31aa02dc6c30002209c00880131eae138a00bc001104e2f6400b81eb0002209c61680011eae209a00bc82d0002209c00b82091051005e0008827002e206428e833f1219005e00b88250a0e20b42a585b7002a004433380a5104635cc60e4017802e0004413850f1a71005e40d8c630002209c37c8f35002e3a74417401798c609dc40c8001104e1be4414822704f2205c00a8013059e095437e871b1b75000605d805b0002208400b80bd104a13f44d58818817b000441080bb00b6271a00bc001104202ec02d84cb002a005c0cf849d104a0d9c05e84e10afe0dac41785811052148436285dd0c0a180c0d4820c86d719543298f011909067e00088210176016c4d580bb227e1e5c02d8001104220640cf8c551035067e000882101761c0c37580150022004c1b540bd8f2e1c0c3758001104202ec02d80150022004c80e8819033e056405e881b06d7094c12a822f01962c541678829191e20ba05ecb4904da272c50140bb817a205c4158001104202ec417805b002a005c4ca88250bea0dac0f6881a86d70dac27b8503224a206205ec82b0022004c0a380bc86d7005400986cc8177005405d881b00261d7205dc001104202ec3b0836a817702ec1b5c8190a06016c00a8011002e17dc3e489d9129606842028a3309c2086c41488250afe157469540bb902e17d43e58a07002a00440098017132a02ec662882480b7016c4158015002e101c4168995104a118427b84ff0a0620a440c856f02da354c264881f06320ca41b5446188c21b8c40d4461880e20b402d882b002a00443bb88190a06118432f8829162a27643e487c688c3016c3348563104a101c41684cb232a17440b484608eef00044108563104a1d8440b906f00f6016c41580110026284405d476184d22a3a2b1c05b1056005400b8994880f016c4158015002e26544128407103e016c41580011042005400b876110361ddc0528563104617cc30887c913a6252c15284e1103a15fc7fd894709063d223bbc05b1b1d1d86203881f00b620ac00a80130dc6158c417875d859e26fc12a46e380b620ac00a80130be61b363e487c11296248c7c5913e8ac70294411861100b620ac27b8503103205b42fa87c3134627341f088150c3d101e02d882b000206ea202c015002e13fc6d0405b880a016c41280011042005400b84071052158c51984fd1f7a20622b1c1eb105a20bc3c7894b139a1fbc2b189db1039158e0f5882d0c1e000441083db040a11744114407880a20bc02d8825002a0bec2c08a31105a252c0f387ef176a2072202c05b104a005400b80a50cba1984411882d105213e45c08c2e83ef24c40e3916080b7016c40c800110420054008801303ee20bc33088290a022c543718527083225a44918a4b227e3e2c40d41f7800220840fb835b87b6208a0fbc527000220840088013193a205c5d7826d103633cc687405b80023ef441040018026005c02d882303ee0004417840508b2101c528877506b6198441484f90a02209440c91710eed0d6e02d88230026005c2028459080e1d843668001105e07dc1ad801115ce206428088292342138e6878816880b20ac023c013002e39e2001c29f0f49000602d88230026005c23684070e4e1f2c6ac801700b6208c009846d080e1d744a58a510fda1d643b189cd0c2a011c00180010fea138c41481eb105a10ac2178405183a188c2ab855501ea204a202c05b1046004c00b846d080e29443f6875d1296138c41481eb105a1d643b189cd0fea1a120fbc05b1046132c00a8013002e158c41581f7105a116420387590eba1d8c4a58a3309c220942bf836708091a160118611183a188c215842f03ba0dfc07a8558880b184477041f78ac620ac20281eb1052016c41183fb0026005c32e882f193207dc7e9440586b600540098017072a209424e8bc480b7016c41580a5105e005c00984631376101202dc4cb07360294417835b08c61a143ae8a5112961dd43f684e31052016c3bbcb0b102d016e0f5882d1c66016c40d44e3802a005c2c0883309c51a16052882f08c6004c00b840486b713dc3428825093a0d6a342c6850a4e20aa342c4f70ac717dc5818dd6892f144419f8e6909e1114e1868ca287830ffc464438f8316403c1348c04850b1f5430c88de84f7232c4388ab1113506ae1758c1080c7014c02a8fef2161018646d81eb11b9017e82a88d280bb1d041b6404597da0a348714041808209ec3dc40418a3a169c0218da9004a0294022804111a6237c77888a2808314742d38da909d60cc42768171004a010c052804100ba232453e889900be2acc3ef405f9d52236c7d8861f0a96235a02ec0450a3a169c6d484eb066213b40b8802500860294020805d19b6051c24a8773139a1d8c2158369183a15243a6405d808a14741c780251de201746158457182e0b0434282eb1676032a02ecef10a3a))) (q (ReplayFast.packedGroup 6 0x2874558816b0cc23ec453780210a4e01642ff879d063236423cec805143a2ac40b5865d11be198446d8a6f10de3ec444288bb00b209b444c83e1044e051c3aa89a30d121dcc68381430f3a1e2424d82ab0d2d0166558816b1176287432e852711be1ed44d1805907c60f840cf807b0632130411f82b31c411ed62938b3d11922ac40b58a6f10de287432e8fb1110a198446d8227028e237c40287190ee6341c0a18a010936463c14f82ab05821a5c3c487b511312b561b387c4958315fc733464991b216044428501113210ec0bb8eb50c921902558ca1d156218dc58f866695632e140f385a5193e2ac44648a290fe61a242f78061110a2804537886e95632e140f583d7077128765c6886f156228740b589c715733be44644ab1913230348968ab09567051c5b445fb81962edc2fd865290b3280428088590e2d287655c8367156607b454f8a1d226a194409a89dc953f10f452c8a9e95672ae444c89c715652ae6287837d86fa2eaa559c8c90af6237c46c8ab314b2194c32b88db0b5a284417580cb054a38f4663886f234a2212559c45711922e34588886e943b195450e853e86fb0df45834ab1a1160ee2550c22f05ae3ad254fcc270ca60bdc32b448980ae014c2444a9d8cfe1b7c0bd49198bd225a452489188e6f1cdc33f4a8f80621cc217bc2f70b5a4162542c32b1e2529fe13c8a9c93ef27dc1b642f7a1860bda53dc41f14f6299a389c08915a218ac3894a7d80ae168c8a44a758a921512389c2750e2529c61738ed9145528f60b88956947705441204a378b52151a499c933119d28865bd8bff0ff221bc432817102e61edc11384ed054215fc4118b7e943719746824a11891220fc84186568b8f171c24c4575889a15d4193903693ff20e434947bd93fe141c3de49ff911613f447649f78e7a1a4a4e5cbfb19d526fe1348396936b021c08649ab961621c24cac1d50e05262640c8307106a0c224bfc42107f125ae7a688aa92a33f1c5b9494d91fa23ac09f88f286a3098c130817106a10ed62c283b49273094c355493791a243a422c80a511b924ae0a2814122fa158a494c6a31469247e3e08a490f92252c48cd0b30805245e5cc896a922b00c402e490da00e2332430c1eb0c3a23b424e885490bb30dc45f435185820d4242cc96912460f0a42ac8e503d623a23c8c67d0ac519263f685eb0f210d463248b58800300045dd402380460d42426c023122d156601185589093008c49b4847804624a2179c00100460bca09cc001004604e2235c001004611aa10fc023043d025e0008023012d10fe0118001087d21160008023108d1a9600080230d49095e011800104ad210601180011b0920f601180011cc120ee0118001123d00160118004805f008c017483980462b0241ac00113fd20ce0118b44863b008c000831c9063000401190ae905f00040118b9e80170004011800a82370004011811a905b008c0008d2c8d43000401186a0905700040118e2a9053008c80941198002008c08c48278002008c6f8482580022fda411c00119b120860008023107507ce011800103e5207e01191808417008c1054199804606623cdc0230f352076000802315a9206e0008c1e903300040118f0a8bb300042ec42a78046000415348178002419a40ac00100462eb23fac023000245323d2c02300022a8206ac001004603523bbc0011c810b6e011800105b51d760118c8080f3000401180788e23008c0008e928e1f00040118d108e07008c38746e38046000478146cd8002008c5c146c58046000477646c38002286a35ec0231b991a8e0118b788d3f008c6fa469b800234fa34cc001004634ea34bc0011b2d19ee000867a800f00040034677800219da338c0010ce119d600086748cdb000433646938002008c48a467f8002008c351467d8046000434f46738002008c33f46078002008c34c404b8002008c0254603804619f22f0c0230d3500c601180308ba3008c34b45ab804619ca2b1c0230d2514860118b5689c7008c4a644e180462462264c0230002183c6a7846d1dfe190c7c384730cfe1d04264893907fe39343ac831f023513260118001093a11b430784cf06660fcc1b68de50856155c3af87e31cdd125e5ef8d5c850b0a1447344619e8e0e2c1df44078bc2406c115428591de12741424405825e03b2142c28511dd0bbe13182ef04bd0d6e7f2912b119d0d0632a829d026244d2177c2ef015d0b8e061819e850b22cc4468d9b1141094e83888b2841b106430341b78a8e0ef453541a98a3e16aa0cfc2850e2102ee28188ec80b7008c0008705045e246c42d82d719e2393c16f83b10d7a012c03986ef036d011e0b981791111005e39c8338802b220c28588ce8027220428588c08023183c64640018002005c41580470375000600b882b0002209c00888190bea1f045248c6b00262c9440d4013802e20ac02d882f0bea1f0449180150175004600b882b1372005c41580110a1620a400088271492391c6354011802e20ac4a88017105617cc02d882f0022207430b87c113360b24321845d06b500460cf881b00221f244ec87cb140e004c0d48fb909c506a60008827002a004417182e5107e2c541a088290b3e2b8a0cfc0150f82248c02d882f0177004c55c405b80b620840008827103e02ec40c80171056067c41285111a8205a441484c50a16) (q (ReplayFast.packedGroup 6 0x7622b81a5003a2eac64c401d834a208c499834501961304052816b003a412416482a50c263dc42bc886d22f2220a0d2c8230c3a069464c8993102e0e6a0d2c82312660d1422a861d08ae2a7c57383d2803b00747b181ef130206947d34817803a19e21a2c455068a1ee64bb828c868b115c3dc41a5902e19e41cd83b9068a069240bc457120d13062a4845508ae24cc2a588231196205c26184c1105e241e64c8653211a16b477d482f81961874052867902d60e6c5e18d209047118c22c816b014a016240bc45710a21ee63dc8c9888ab205c2968c9908ae208c28d8454904705ac2318c990c3a0a3428d89930c3a3d1240bc45714b2205c052805908b2115c30e851b0a662a7c64a45a38cae194c17585a31421205e22b87b98cae194c17585ad14211e76281882f0bed1e0e6c3858112691cc665c8c9f116d18ce2268ad1088e06f41df41e98bc21bda092c8d31196233c4c98c2f202d0336092812d019906be0038730835b06b40f481ae8bf7117464d83d7117501861558af30fb501661f9805911be19742b685fb11b61e74442822707e6016446f865d00c218cc3c1810903ce2f5c11f80cb113209e4161886f1b7642f438d88c90dfa11ec8b2406180b2237c030856b1c25018614f85fb11b61e74442822707e6016446f865d19fe25543a688d903ce032c3cf889903da0f7202cc5fb0c3a236c3ce8885044e1ee40cf881710de016455b8dbb053e207202cc7b90bce17ec46d805911ae152c030871b0e322f7c5f389cd0962056441188bb0c4a43c41f148238bf6236c3ce888500c2016446b854b0e3a2ef45fa83cd15e215fc3dc871b17be1c644e6861d033e20144c28624902f205c41187b90bce17ec46d805911ae152c0308bdf0962056413c8906922f36f444c4823902e2f9c41148178c3a1ee40cf85fb11b6016446b854b07e61e7444288050fbe189414f82791eae08f446c8153102e380c44c48238f72179c2fd88db00b2235c2a5806117be12c40ac8279122d1ee62fd88db0f3a2214113805911ae152c03088050c3e1f843f187e5177a2e643448af117ea0f3441187b910dd208e5858a1d028636ec15585ab04061b0a3dcc5fb11b6016446b854b1046187c3ef8bdf04f21ee446c89f102b22f9c48bc24100f63ca2411c61d1046033c044827908462af41ac8e1f04820fe40a9896290471e74442805911ae17ec46d82270a960184402886f104615fc48b8bf5079a287415280cb1bf6261250ecbe90c4126161ef829f05560ab42e8872d170e0564121808b201624b46084917844e1e9c3d889cd0d1244a46dd80cb10770b046484823844e40345788c0301961ec414f86891b7620761608c108bf714b440e88d903d6237c1f986610f3a22145318dad10de226441180cb0bf6323c22b8b111191208e7c88c72903b07ac40e40618f3a221402c88d70bde3f6c27e88db00c2236440ec20911bd1f3e07f89848af3152c1138eaa80c708fc11e81530536018c07e80e887e705ac1f987cf1e3d0fce2f7857900c20fcc45d896f02d60fcc45d85ef0af2018444c918504f20f5c55c886e8af30fcc45d816b00b2235c2db857911be0bec22088d88c93161c349457983ce05ac2d280cb0af222643ce8885044e01647ed88d7100a192446c85811e562ed43f787f3177a1a2476485c90a9e208a324c3f3161e22ea2bcc79d02d6091c32482cf07e622ec2bc87171336367c32145798f3a22145008f5710dd0fce0b583f30af21f3e0f38c9e8af315e444c816b07e6079c06582d7045e17bc030879d15423d5c7d6886f11923264343479390462fd21f9c91707e6232464c83df02d6237c63685791132016446b88050f9e23643ae8a5487e705ac46f83df18da15e444c805911ae1e7444288050876245c3e788d9093a13f47bb8f2b0f260fcc2c5883b103a0a7c15282ad0fda1fac06585d117ce3a6c51386b3105602d404183e4922f0f7c3ce80388af30f7c2bc891711be2874437816b18da051c6bb80cb04da0f7c5018a27053e349c0a88bd0943b05ac02c88d7150609cc52e88d905f614b446d49178af205ac0f38a3f03ce032c0f585ef00c221bc3ce88850592280438b899b185a43dc46c47e997ce294448b4579993223241ef816b00b2235c40287e911b215e446f8c6d0eba2b4c514857f058232442d2457991b217bc030858103d61e74442805911ae13f40f3826d193e3fd42bc83508fd32d2c3a347b58d2219fa3cec79d1f6e22ea3cec79d236221ba3cec79d11be079c13b87b507fa3a1432e816b0832052c4648ef911311ed613b87e90f6a1e7446f83fb1932197457d47b591b21e7446f81e701961ed43f68afb0cba31dc0b547b58bde1e7446f806100b2235c13b87b48fd3302c46447b5965a2f9c5ef84f9093a20141f083e319620c7c03d807d010209040cc815915351e7602c88d713ea1064464879d1802236c3da88d9093a1fa45888b0b1abe22643ba80cb05ce29445ad89dc8fd313e42a58147100a11943f487750f521f7c24d83b51cfa388c15686968fd3119427c854b016a20145ef8be714a22cb44b283e302b201ec03e908711321fa41b786a28f6b01043ce404d8a9601345fc479d93ea106464c861d1e3e09dc6ce8b0c8ef33d2c32045ff85ba376202cca1d0bde2ac40b586610a4e29bc7d8802100b21de41958d9080b3) (ReplayFast.packedGroup 6 0xfcc47f87ed14a23b1404787f30d12017c03388f71b32231406b88e9101e158c1a8887904e6228c7a9809d013e1ddc40c80690e060c021a8cbe712e6024c40c869305a220ac1f280b7060d09ce01380671b32035c474827306a23d5c478435191ee23fc8b984f906a112ce2398f870d25105e0c18fd081370e6c1388aaf0b42199a04bc58902e62cca033c09b00ce105c013809719d5026e04b80670135025e20f8cd7012d123e35483b888ff19cc3a443b98cfa44da04bc0270882025a1abcc0919e1025e7db888f004e035c47488ff11e2469c78f8f2b11ee0fcc27c849d1ede019c43c880f06ae0f5c4698b750eae025c67e435792961fbc5f2406786ae009c033852f0cce35aa1abc02706ae09cc8c243579eae07bc06b802711fe14b488641ef84f22af20d8c99b1dfd03e601389cb082e0e6c69940d7804e035c4e3866701ae149c59e826d01ae149c20c8a6f1395035e06b86f901f2035c0d883b881f3035c01384b91e89035e06b80510a4e009c76380f9083e0e6c462848f0eea2f9c3638a6481f319bc06bca6f013736bc013c02703de026c0b48356815b09b442f40278136009c33091a10f0a29642cb865510f2234c244813701ae0e4445183d101f24052013c09b004e36b41368106804f228c2598879004e106423f4027813626840f7809b096621e447888a311d223dc27c80a5111e00840138177015a13141988a2714660a7c7b987968967026c516447f81ae234a0f7c09b02cb02942d384ed09d60cf40aa8a6a81af029477880588137029402c847f11a640f40f78533111e0594451852d11ee089c28d88f102ee149c474849d09ee203c36c85830b0a1c7c26f833309661c6c38b86e714a20a3c3bf81590d1a1a3c12086710cfa01ec04d823101ae1a72259c51b11e214b447b852711d214cc447816511461c04262883b09651c7e3ca87970e4e1bac344877f15561ed236cc227093a2cd43ca8797165a1c9c37586890f521dfc2598aab0db11c06052847f11a640f4299888f0a5a23dc11381651146146c478852711d2127427b857f0b5e16b459a883f0f2a1e5c596810f0e4e1bac34487a90efe12cc36cc5c90d1a0b2c1e5867c88ff07bc299888f0a5a23dc11381651146146c478852711d2127427b84c507ae1154462857f166a1e34380878f095a05644d1847e898b228c0bb80cb220a39ea22ac0a5038e32444b08a6b0a8245d41b88db720ae055a1a2c2b303ed07be299888f02ca228c29688f7044e146c47881770bfa07bc53388791d8e0d142bf85af10b2321476843458caa3a2c1608ee51cf507be0b280a504f2009a0b2c1ef0bfa149c2968107814a05945678241057e041c17389dd16022e4a0b2c15302a238043268164857f02945678241020e0d548b082bf1e7e16b40f283770a8905960b285471fc615021a0c2e7192107be0f681ef116a0b9c21e81c7068107be28d8ccf11e2234c43c80a500b23b1c299888f101e087c24741d38f1219f200ec4c50fbe1ea438d81d303de007422a8c990cc224cc11380590c22208c22f845b185e200c665861f0c46154c2a882ad042214742b185ab19b60d14796867d0d4a3c143c444c588aa016422c84c48a3b143c2d38ce9189a034c633853e898b1c7c00e84551932198449981d30a3a169c7968ca700b2116c22f84c5094a1b9c0f782270c221e7c155821119b605dc165819d02be1b64349479f844e424c55b8a6f10d91c7e22a8c990a3a16bc2d6883f003a198449981d30b4e3cb4653864d0afe2cb437e81ef00b218441e18cdb1b7a084443690931a0d147622a84c519322cb437e801d0cc224cc0e981ef08ae196c160871f053e0a94108851d0196336c62582eb0f6620fc1a2850f1dce258238fc01d08aa3264330893303a607bc02c861108ae196c160822721260c0228ec01d08aa3264330893303a607bc02c84570cb60b042628be7044e0a7c28e814710da09e453f823f129222e228ec3070e321c7c4e68b99183a141e2dc849a898b115464c81d303de00743308933044e016430884571996152c283861f0fc21f945de8689168e2fd42bf865b0582465a260c32b083e36420e9c4c108aa074c665852915a90d5e1b384c283a713041a2845500b2007464c866103a6056422c83ed119d084614f82a517ae032c1738a2b1b9627720e9c45500b211642608345094a065c22a8059003a3264330861d08ae233c22f845b024a152c27c83ed0fc22ef41da867f0db6074c66d8acf210e041c0ae861d03923eac85a82be83a7115402c845b08be007464c8661119e152c260834509f2129430e81250fc22ef41da867f0db61f9434487df165a1bf45ef83ed093a065c22b83570afe196c16082110556074c2e5849106090846630821086af136c7d58eda836305b428e89a103620d5c26244c188aa010464c42ed8a3a0bb222ac01d0c3a0294333820908aa3edc1cd445590a2032c22a8cdb014a05ac00e861d0cce07bc1048da3208d1156052801d0c3a199c10991a6803b115c22a801d14b2326426087b90195130600e845714b205ac22a861d04fe36b4260857f1ada4392260c01d09821f9c0f744c1803a115c52c8cdb054a05ac22a8817208e1e7c879821b0df613042ee4817930e05c40aa80351e2a1bec260c5491ae90f4e7148e52868b208c46641ef9046220a0d2c67b1c15)))) (q (q (ReplayFast.packedGroup 6 0x14040bb8de90481017630886230fbe2f9c4e487e1177a017424886110c461f845de87df17ce272402e854b0fca1a2430e83091f1a16f4212875a80bb152c3de8bf50a51011e01b83d1083227d400180a500b2117c22d834902ca0ab4155898b008e30bc2a587bd0fbe1f843f28bdf17ce2ef43448f250a9632c42b188190cfa172c2e2849104060c1a023c1651316201c1e88419053e0d2402e804707c60f8403d8319047e09e479a88710a4e3642023c05d054a032c15582ad00060f4420c89f5014a016401b845f08b60d240b2804d0c2218743a587510eaa268c5f389691246276434487730fbe187c6e485630cfa02b417e81a114de219c4398865008e140442341a191c6226c22a87b3110d02b624d85bf0b7202b413c8da511c6226c44382cb078502b63c4886680bb0a94065829f0006029402c8611028e01743aa89a317ce1a243b987df0936187c2e0881d060d01761e8841913ea000c02680b50042051c15582ad054a029402c803708be116c1f183e100fa0c6402e876d0ec61a243b9849b07921a5c69187890a4e226a02ec61100ba1f8c5cc849b079a180c0568ba280bb18446e482f2806f000c05280590c2200dc58581470eea1dcc5b48be7139a1d8c15682ab13920f846178324806f00dc0b283d1009a000c05280590ff2219c439842510e23ef4432805d0a4e06842a4910e834305dc11385010c22187c6f287df0fc21f941d586e7177a1a240d083b515561ed400d403780ba0f441a48165009a000c05280590c3a107464e8a6f099230bc2a587df0fc22f7c5de8a5b006e11545a3852990fa109444444558afe1152264ca6f07a2327427b82791692107402e80030692059402680a500b200dc264829f1ffa08f40a982970536193c8328b010b85132644d88e3110e05dc864880704fe184430e86230fbe1f843ec87e508aa2f9c3738bbd0e461a242bf81a1085e17147d5801b18322122212c49d08490eae1cf83ab14710e5e33a8cbc80bb0d2400180a500b21324249832f079a14a430887d90e4610ac3ef8be707c20c3402e86110d6e0e5a294c9db0195132630887750ee62f9c4e6876307c2187c8aa842b063215241b490c087a3000c05283df07b90e462498c2b07922bb21a4c0030cc230043c283490b460f4409b893a8693000c3308785009a29642cb86611eb60d241c843d18cc21e1c2d1852d072244d41e8901485071e1c14144258c2230bc2a584f90fbe1f8465d8dfd165a2ef40fc8231063e0c84003867112821d04349845f06da3792192cdc908560c34547832482cb000c28d816488230b9c327895a85df104464240518b4e384460b404d84da000c026805107be280c0a882ee80a3109402840ad861a330a028c051000602941084051809a00740288003014a016474787e3173202b4262cb0b1fc902b600180a500b2013400e86111d1e1f64391842b0fc62e643ef8be707c20cbc8b1830d072e1cec35740519fc2000a026c00308323f840018419009a187413681071425013602883df0159000e001861d07be36640b5804d00b209b422e82730c863e1c2398d9d0ee6125469482fd0cfe3a3c35983978fbe1f643f18be70e462e641f1842f1616346c0378082809b01341ef89f9073501361ef861d072e257402643978c3a0f7c01c800304da13142948396898b131400e861d132646c47418dc30c3a264c1ef839b00b20074001816b1b3240ec56982c113ba023c69e811b1fe11316001861d18b10fce03780f301b9000e0b583df00060e6c02c845d1ba20fcc06544b984f2018a1f9c3df00060e6c02c816b0c3a366422e83e584e608121c9c81b0cfd09ce3f687eb0fe22f9c5cc89c901af12540a38004809b0f7c30e80388007000c30e83df00720f7c4fc4003800618741ef8d9902d646c406b839b051a032c1ed801d13f209cc026886718f621c41178e490fd509ce4678897119637fc42d404d9766227c026889a81af14cc30e8ae70cce05ac02c91b1000614cc30e83df1b3227e44d0827708320e4c06b8db91525035e3fe889b112e1d74264400382d618741ef8d9922e2035c1f2805908ba09cc433814704ee000c5b443e58df20e6a139ca930fd6273474780f9853e1e6206bc61d1e5d019e22e8b9d10b5017e6d58a00804f009c02f806713f2019c462802707360fcc02f852d1b32035c47488ff16ce03e4469811b04e620dc514808f058227747a940f98832017c2968a4b193a03e202fc067004e00e47de805e813712744e2405f80ce017c146839b004e412c04d8bc30a6d026e04d803884e71fc45cc87ed00ce23141398495084a371443c411b8eb229444d187ed07c20f8c18f811a84e71fb43f487f080bf009c47f805f11a609cc01383f311fe019c6cc8a551dfe228c7b78a6d007109ce46988f7004e035c47f87ed0fde29445de89a904e6161c19a83a111e20f944478fd917dd0f96033802711fe29b48d88e5684e7035c4748067118a234c01383f30fda2f9c6588d9911fe017c1a88a5113520cc43f88b990fde2ef45ef88f7101e09cc2d5854f07ca23c428d8c15168e223c24a86670c163b1a139c0d711d2019c46288d3004e0fcc3f68be71962366447f805f06a229444d487ef177a2f7c39a827307ca394419c43e591ee23fc4079173005e2cba1a8c7eb0ec61fb45f383e301e610ba139c8d3004e) (q (ReplayFast.packedGroup 6 0x393c41887a4826f06dc09b8155097a2aa2132c0871156104444c807b00b22374044886f04ca06ea043c5a700b223746488961038e0b0483283bb036e15045118ee71d62174c0c288db0cd62214502891d010e21ba208c191082216c417790a6882310442d8c66f031622140b8861b1156016446e867915ea236c2858227086e1f243e685b113b21a2432d819d058209640ac8abb19e919e602c88dd135e186c45589cd13b6237a337c61b115619bc46d8af511be10dc3e189cd1ca6152418b8eb107761d32337c61b115610dc2d8865b20b216ce19e8eb08b631f3434487c9177a016446e88050afe16c42d99059107e403c6de888510de382450288351a0d198615a8191038e31747f74095827a025405c4123823e048c20040fd81fa3a422e7c5cf0fbd19467a1832d1379082e24f820a8c5b3a8c09f461b8b4e3fea2c7c6730b1d1836751843a8c1709ac4f385fd811a3a422f1c05911ba140c28488d90882235a2edc5550b550f1e19d83c68b9f27ec21b45779bb619f435e4407893a290441e43d1922e21ba17dc2cd0d250a7672a8f891059048602c88dd09fe12745728159054a22ac15582ad05f6238402c88dd053e201456687c30f921f2c4d18bbd129607e45038b9912820a7445d832107a20c7c1f185ab10de01f434786930d9a048214ec805048601ec044886f028e02e4203810f012a3c6c5158898852f0a5c14e82b9160108664028d1b0431101e34b849a876f197c49d805911ba197c2e590590ca20edc2bb86cb163621bc135862d0bb614c420345cb9d76254c82c45c9828e21ba21bc059197d0f4605a81d900b22374402854b0a0a17c43e187c9134627345de89d91962172444c82ad0ac616ac21b868f0036172c5a38bf5162a2fe41d28dbf07a1172e65881d91051172614f8159175116fe28285e10e221b7463084fc8b7300dc5be453391ae029447544fd813e09440918b0889bb3b3c30d44c18bea1f0430784751e4e1e42220c51114d10b8e1ec81bb0bea1f0452483ff0806026482242e180960b82140c5491c421f6c0458e1a84331a5c24c41ef99b62862008c011114a0864451828108822274299887d113613f40f785b910cd086600888a50b9e0862008c011114607ac44f863705c62f842e542e387b20862008c2810432110444e889b002214cc43e84fd03de219c3fe8f771e56051c1eb889719b6127424a8b690eea1dcc3b882ad165a27344cd8b7522822c843c8428183de14cc22082190042149c20f83d71509086610c8895000618344514219912a000c45181eb113e11041cd8899113a226c10c889719b61a2c452865d0502079c171421991361064220889d093a14cc43e88950006228c0f5889f0a0207bc433839b11321ff40a381e711261e0430c88a50502197422b845f08b63adc3298aeb058208646598a0108261c6c1988be7165a0f841f184dd063e01f429044418b9207bc61684c10b6e16fc22088a30cba4632140c8990a6621f40f7886716161dcc3be81e70ec61a24449842f14020a0468345cb83ce2294299887d03de172c43345bf8b7e228c45284c119b614cc43e81ef10ce079c2e5c8930c2e30cc8218c748b7f13042db84408983172444f44418a6607bc0108003112a110428784c08883000c44a861d03de16fc22045c983d6082445145338a661724754889e8b9307bc43385330b96228c2e4889719b60ff40f3865d112622946a68e248b9716dc2e58003112a18740f790910b7e199a2e5c003081a22522e4c5c9113e391c29945c98a6616dc0f78c2c8a673edc44a839b1132000c29981ef10ce051c45181eb13422b9c0f384190cba1e0466d8e1883df172c0f785fd0b9202241ec8a7f1132226c7ab889d0a5a29ec44f8241114605641f641ef83de17222e5cb8f0b9309e45228a6f1136225400188a303d6227c3fe865d114a3d5c44e839b1eca160444c8be10c2a178c8d887ed0fd61fbc3f9887d17be2f9c5968caf0ec62ef4344822717e20f9c3b5842f0856345c2e4854f00de0e841888c19102516fe4338147014a2264001889511363fac44f8c2f0fc62e641eb8cdb092916e60528899000622547f5889f185e1f9434487e1177a1f7c5ef854b0c3a1ff45a38d07196a15fc63c83cd130916be2fa88fa8b4727343b18ded0fb9164e36883f28afb09d46298c290836023c75c88d08a6f1b2c05282b50af914be44280a5112114a630f86231d9a07741c28558899318443b387df10ad11560bc82cb049d10963e686890f82248c16686bb06050456180811506110f567dc88b887a305dc2c943c3917e000c478865d14cd0eae2d78c8487270e4c45f800311e219742bd4393943623c400188bf06ce19e21a4c7cb17321f044cd8e0c864b13ec7c08e8d05510bf623989830cf90bce33a873e842f11b424e896914921c8c79b914b16ea3e74215833313ed06861128e3682cb3f5475f40ad80da0942026cebd1d8900de0ca9175042e3242001c61d0006029402c8611009a05941a483d1006e23b4405889f020621d41ea8147008e239424e8a27053e188c6938b690fbe0b34165845b0725011e7de8367008d017604186770d69011e0e38b7d0a82085c0ca403782ca262c00180a500b2184402386230fbe2f9c3f286890dce0f4420c803713ea0d240b2804d07c601ec02e909911c6226c864888704f2) (ReplayFast.packedGroup 6 0xb8e153823900b2237402784a511c213ec284907d11b222142ce841112e21f6c46f865f15ea275429b84b509120bc2153c04f1176016446e82a7095626ca153c05911ba013c45d85f10f862f5415342b98a920de42aa854d11be236c7098adc854f013c02c88dd117617c43e686890f962e643e08a490f92252c3e189a3047223844028765052e22641178e9b11560ae416582e3054e051468d875309360c7c33886c285c715242ab854f11be236c15a8adc85730c0c7c08145054f20ac3a9429780b223746588805082209ac46c8297119217347dc81710582416409f830306023e041ce8141028a07f43c842978822236402c88dd196220144ba8297054e0b04130825f011e05c42008ac1027d0a9e1808f811cbe158c33e8e9f03fa04fa14bc14102460c0a11cc04f1176016446e85f50f86268c14b8cb104710a5e3e189a31cba22ea11cc04f1176016446e85f50f82248c3e1800b016a238440287d7063e08e438185d10ac61acc14b808300da17647c2849d1132104446c429791760a0602c8b2711b909964d183e28473013c45d805911ba17d43e189a31416002c46f829f11c20a840ee894911563a44836815302a222144b5877b20ca16cc46c400b80b2237445d85f50f86268c1f0805911ba17d43e182ab063e273430f85551c92002c59341c38de6006c17f81a2826f051c3794135811241b2095c147140a341c41a849a8233458c191410d89aa100a062c1c71bed021e7018ffb038a3212027c05911ba17d43e6868902322b7c02c88dd021a013c160808711b203146448f0707e2235c46d849d025621bc5028e43110a0a7c0b081350c6904ae02c88dd084202cc044888507f233d418c829f1322350c6d34119821a013c04388d900b223742fa811902431f04491805911ba0b042f4819f05ce22646b8824f110a05c40b08fd08233237c02c88dd023241e445541198f862734086804f038e41942d690350a81043602782c1010e236402c88dd100a238408681c70232237c78f899f11b610dc3e187c90f8227344a5899b18ca08144f9857f08d2320c2a080ef0a92157461c88d709f620f40ec82a8823304340e388e1009e0b0404388d900b2237415b81190f82266c4918a49024222640dd8d9f0f5e0ffa090c2e50cd216643314119821a021c46c805911ba2b342f888d709ee1594887410d823222aa027c05911ba04ac46b808711b213ec08688df0be61f244a587c3139a282c02781370cb615fc2cb8b5911b605c42a589f11f6a05640908fd1210904de02c88dd0256235c04388d909f6043446f85f30f82266c3e189cd100a238478f914307d606ec6cf8a29040a0a9c455410d821a367c09b805911ba021c46c812b159a235a09bc137021a238402c88dd010e236409588d709f61f243e0894b1336070c46d855f0a8231dc2bf88ab0c8e2d6414b860c8387238446c85b70b0242046488c111726430c15c80e8826f043402c88dd010e236409588d709f6071c45588e107be016446e85f3024f1f044cd85fb18ed043608681bd15a23f2c455812b11ae021c46c805911ba0f5c56687cd0d121f0452487c912962324027856d0cbe236c24e84fb100a400c32d8aa90afe14e44ba810f16b2208431a8899053e36f48c5886f1a0e2a72086cfcb115604ac46b808711b2016446e83d7159a1f0452487c912962324027849d09f620144ba865b15be15fc71f8b59104205c444c815704be049c1338235047204b40868fce825704ac0b48c8900b2237446f819f0502339a095cc11172603fc71086508233238465c805911ba09fc06285f30f82266c1eb88c90b4a28a2062c08711b2016446e85e309f6221420688d6809f013c6088b9302623e6a027c04f0afe115c04388d91156031446d812b0c9638fc1d588c9023215b446f4119821e016446e84ff100a17d43e187c90f8227344a5892314921af43ab866d0232100404983d082570f14861848c818b165c095404f836e054c648804f077a14fc0958655018a04d648e862907dd03162a488ab00b2237446f819f0189013e027812b87ae121a027cc91115606dc0aa81c3010e236441f813504ce226411781310256054c22b8c850caa232409b853f1df60ddc01d838b04ca3b7c7e788db053e1a1c663886f009e2212132c08711b2016446e819f0bea1f0c26387d111ad04de02c88dd0a9204dc46f819f0d2904de56f891d0c52022c086408785ea169c0438c17160e06dc0aa81bd1d6213b41f48efd068e1d34637834b04ca0fe43139102810f0bd42d3813705820bd42d380591756021c1f48bcd09da31bc33582f50b4e0b045d5808707d2151c0e18961080a1d3419884111132016446e8adf123a18a417882e3025226d21f4c2f50b4e0eec0698a6b1df60e2c0aa84ed04ca0d2c1fc408785ea104444c85a700b2237475884eb02e205440aa84f70a82151c1c685f90f82248c64b88ab010e41da17ac2f50582016446e88e10bea1f044cd892314920fa444c81bb1b3e0ffc5148647066217a478e43e98376367c1ff864706623d5217ac8e105ea226425e88df00b20fa445588dd0bea1f0402c88dd133629e40dd43e999220fa415b44bd80b22374265860f0bea12f43e188ab139a2c6460842f585ea023c02c88dd0376367c58444bd845e0b5c02c88dd100a3f045b585f508d2119c3e0899b1246))) (q (ReplayFast.packedGroup 6 0x2e2090c11111b2002c3ea861d1e3e17a402c88dd0242043c4a382eb11922e4432a85f508ae1b9433587c10f962c6c7a185b7124629245cc886f06f20ffc2498dbd066a22641e7845508fd0486090804f1175049e2d58f748243049c090883e824f002c3ea861d0baa3c7a090c3df07ba016446e85f502222364005861d1e3e120c09090028223002c30e8f1f0faa01642d38111024e3a2c79090530cd5049e02783dc8223016446e800b0c3a3c7c2fa87c11492169c3ea894705d62e4458384570cd60f041988c7e8173124c1ff83a11089002e02c88dd1372002c437814700b2237405c88051336049c168811111be17d43e187cb0f9a27345cc868900c2077e0ef84948223266c09382c1022222ac4f3896b0016054c748804f0119049e05c8c3d001621bc08886430c8227cc10c812711bd08660a3805911ba02e440285f513a22dac3e587cd05562e64344830703fa077e3fa8aef17f1049e0a3805911ba18742fa87cb0f9a2e6434483070606095c0ea870b0e860abc016849b0b7a0f3a005c0b9016a002c44c843b009e016446e80b9117617d43e087cd1336248c3448c3d14ae19044f980ad964e018e03186af0146020c07d90d0814701c405640638d7219f4051820104a9002e02c88dd00c6237c13581111156002c56b8379094a049c44280b9100a3fdc7ee85f511921f0c3e087cd1f7227344cd868905823b3411186430fea38542ac4063822222ac10c800b84d6044445580b90c6e002c15a80628017049c442805911ba235c6f787c113361f0c4e68111115602e400583df0bf60812093c05911ba077c0b688d7024e17d43e189cd0166002e00588de824f077c0b688d704d6044445582b5047e350c03d81270f86268c794412780b2049c46e41df84d6173c0ef823c8017002c31141df822222ac14f82b50c46237a093c5f1159a13dc1c788d88223016446e811111be02e416486370bea1f0c3e087cb0f9a0d244cd892317321a245da8c77145215fc64c812703be21bc02d88990b9a0ae401d81551ec10ae61358e13214a2ce20efc57f059220140a38adb060e126c15082a3043607f41e4869711b615bc29185de824f016446e80b9024e17d43e0899b18ee2ed43e6868906921f0c45d82c9100a235c0ef814715b60c1c15082a304ae158c140c3210fad077e05c863700b223742fa87c1133631dc64c82c914522ed449187c30222237c437805b113217340ef819111b1077e31b8c990b9a15fc265878302aa198a093c05911ba02e41ef81270be9044602c907911b902e6027811111be016446e80b911ae22ec2fa87c3139a188c14f86590501044605c88d7022222ac12e8e1306f20a7c470880505c621bc0a384370f9a0ae4344889906060b0464481df11b608e4442816d04d2280a171c8e10172235c08888ab04ba384c1bc829f00b223744028c89053a22642fa82b9845e0b0c3e187c10f9a1c1449186891f0a0a2414583030602072c039892a853b09ac2b483dc84bb238458288db00b2237414e886f1cee221428585f900b223744708b0511b60a744378e77110a142c11388050f861f243e087cd13462ef44918a490d12097446482b911320b0c55589571f0a1edc7318173013a0a8434b8e091912354434c88ba8573016446e8d4304d60bc212ec7c11246238414e886f1cee221412e88d921e62264153cfb920b202a424185c284bb144412e8f98853b2c1446d8239110a05b4073423980b2237428585f90f9a1a243e58b990f922ef40a3805911ba2014116ca051a0e0b0441a849915823822088c0b911ae238415a8c89022228ac132808d1f31044605c88d7022221bc10cc169056a090c04289d707ed068e0bb882c822b142c0d1411180b2237405c88d7056a322445d85f50f9a1a244708bb10cbe236c13f861d100a02d40a381150222075418382c1053202347488b95047d04560a380b500b223742fa87cd0d120c0c68382c1110a0a640b68e16822317d40a387cb17321f0c4d1849b079a397438140b98172016446e811110de17d43e686890f962e643e189cd028e238440288df1d9a0184489861f057200c43a486f28173013c45d805911ba044443785f50f9a1a243e58b99140e1f244a5814711c2201408a829f056a384c184830311560de40fd82c1058e0b0c44c841111b213ec24e81df11b6341c112888504d2098412f808f02e202e426f821901021a7a0efc3b708ae3aea08ac4a511c2016446e811509ee13ec83e88d90cbe0df208ac05911ba044443785f50f9a1a243e58b99028e238440281150a922b7446d849b0b820c241838835058230444554115809e22ec02c88dd11c227bc08a81591ece090a08ac8db00b22374088886f0bea1f0449187c9177a23841548ae511b217ac394841111320454442851f035208b40d582c3115504565788bf5074a0a72088c05911ba013c4708239054e0b8c2f889cf0f861f243e688df177a1a2408888ab056a0bd413a8885022a236c32f8536822b20141138af117ea33d4184811504060b040a2896b0d2e06cc0ad81de85eb016446e82f1917617c43e189a31bc5099613582e7214a28ac58082608223016446e804f117608e415382e30be21f0c38287c112461f3434481111132238420888d90552056483f807b04c9044611782c31f0a0c0c180828b0512051403981cb0221) (q (ReplayFast.packedGroup 6 0x15241b48de4808f07147719075209d00960f380270006013c0ca8213008e009445f404784320a7c02781e7004e000c0ca8213191e2304146800b01f2132c02388bd07da056411e8279144d08660f380270006013c0ca80f90426088c02388bd117e0044146800b0c22188c3f08bbd191e23043ef8b2d0a9625045ef8bf107da13e41b78801043208c411b82cd049219fc519830b000108de31187e50d12349c7468141028a0c743494223832a00941094219809e0a3400581e7004e184400186230fbe084c07c84cb008e43ac45e4213809e08620cac04f051a0f740f380270006013c146800b0c2203e4008816b0bca29543f589cd0c460a7c027828d0972289a07fcfdf0685013e07c822304ba15fc1eb83d9009e30445c980ff01a20654109891d02d6367c7a3861517da0da46c087ea832b088c60883d7004e00741ec804f0c222e4c068829f032a152431087d90e4610ba0cac41f04462e4c1ec8f47182203fc07480551df6095c029825d01f20fe411b823b0c123f4427389f5032909761118c9084a30e641c585428447094414a83d9125a00ec1df812f01f2088c53581b71d0229641098db70a3a0d9a12bc1c700661182128c3d90016079c0138611058203e41eb8db5053e0acc805857f04460bac0b586410fd627343b182511e8e0da400e842a84a3334401342239c7e3a22109c65d056d03e607c82e70682071c71f902f13b903e607c81e7004d084601381eb0f7a21544718501110d03e630e896f01f107c67a181f081f30a341ee826d01f21074205822281f3079c5b781e7004e000c14680f905ce3b0c10987e50d1208641fd83d5042240aa10cc28d07b9084e00586110422188a0eac1d51855010e2d38042836b18543ba877114a2266c61d863f030f0cc460a40f983ce061c10980270006061c14680f9117a2004005861104e23b0c45f816b0bca06d48a086231c460ab42d582390fe22e6410c84948473260c25941b58fbe1f643f18a5113362e6432184950582051c130886b011e3b141ea4187804e000c07c88bd1182152c146800b0c2209c430f87df14a22cb40c38667155e06d20c3c027000603e445e82e71e8222fc24e84f904e20b9c130808f1e8222fc3fb8171030e0a3400584db0afe3fec6428eb9117103e60138003051a002c30882710bde03e431187df14a208e403c82e7216e09841fa88b88473009c001828d0bca18dc6068027000603e4146800b0c2209c43338b690433051c507886a83ab3bfc3f687f117ce29445cc83e106320e42088c14105a60c0a048c0cb116501e60b588fc80b3056468a400b84320abc03c88850122226412b8f990122226403c888503aa236c113805911ba142c2fa87c913b2044446f821904723a440ac819d02ee2364157800b0bce235c0a98ae50b4e2e9211cc2af00f22214048889903aa236c113805911ba17d43e686890f82248c10c88ab12ae3e14161823921e605c4047830710de236409d85a71d621f4c276834f018d024603c888503aa236c02782af0432044446f809111ae09444558239053a21ba128c2b51f310756157811111be002c32f80c281230244437805911ba01e444285f50f9a1a2415782190222237c11c8d0711560a7c74881531c05024602c88dd00f22214157841111b2140c02788bb0bea1f3434487c114921f244a587c31346086400585e704d641fc11f8159053e0a5c1544079855e086402c88dd009e22ec08888df001617a42f3880501221044843826920de23640ac823f11ae13ec15a8acd13220c8445587c30f921f3418f80c31416252c32f88db1242075416082c704c2097c047817116b201e435241d580b2237415780910822236402788bb043241bc46b8acd0f9a1a243e08a490f92252c3e189a304d208fc14f84fb210e0564154800b0bce0a5c2e483028123016446e804f117622642fa87c31346075404883e083ab0abc08888df05820b0c16582cd12d622ac15a88ab0c6e044400581ab038a1c94425839d0d25024602c88dd113217d43e686890f82248c10c800b0bd209440478091053e0c0c09d814710de09d46144091809e22ec15786370222237c44c81d51156097446b800b0186197c46d85e900b223742fa87c1124609443e686890f86282c10c85e7100a090c836815910de24840a3809106060a8c41541d580b2237402788bb0bea1f3434487c31346086408888df100a09fc748906d02da21bc46b814719620c0c18381d50e0603ec59342af8432016446e804f1176044446f800b100a238439880c3056a3a4433485b70bea1f0c3e587cd164e268c5cc8689055e10ec15c906d02da21bc46b814701022c6c658849b06060c1c23381d5024d0ae6470843b1132044446f800b0abe1cc42f4805911ba22146b888d91dc6054c85842af8016016446e804f1176044446f873111c2086415a823f0bea1f0c4d183e10f9a1a243e58b99164e32e4402826b10de051c0408b1b093618ec1c08dbb132a0c0a10cc07b0431095e02c88dd0bea1f34344811111be002c14f82b511561edc061865f11b5088e79182628433016446e804f164e22ea090cd311059044608888d900161f5430e8f1f0bce016446e8805024215fc2cb8e3f11b619ac17584ff1212195c3e187c90f821f2c3e6845707561b944e68bbd129629245cc868911920a7c3128fab2316) (ReplayFast.packedGroup 6 0x23ec4078f1f0bd2389c5d5903d11a623c4566894f0f82248c5248f091029017e052814900be03940e380670a8e2fac4d3892f06ea16d417c406780be02940a480672246110c7a34067814a052402f809b038e110c53a80668137000c03c860f11f5019e2148067014a052402f80e50b3227f42f385050136183c2f887c915ca252c0ac8fd1190e05c441f8a311f2a23c204dc42900ce02940a4805f01ca16644fe850507b60f642bf85e7102223fc46388d50be23a9481687c30f921f042978159141627345de8923041e105c5648e991f560e747ca85bf0371019e474860f0a65017e05281491b6a029402f83450291017e052814900be0dcc29e909c80bf02940a4805f088a071c2a280331b69017e0528a730291015600188fb10f2029481e8b1a80870f841f18081105501060018135169900e60dd8eb903061a02013c00310ee2cec47d40258bea01e2010c00302cd007630b82c919f50046052800a800700e401280cb008200841cd800b0c32000c008822f008607ac1b1801d117e21ac46090cb10ba3da445c841913ea220484a8eac803b00e4010839b00160104001804306c6015457d839b00861874108800b00aa07ac01280cb002208bc30c806700be115c22d845f1d6e2bac16080af003a1c6c3d4809b0162009a04dc87101362192058c859028e1fec44383030f12345c4ff40af911220240ca88ed10e6280438d871d17ce2ef41f183e115e2020403e854f1055017e01280cb015e2224476887321fe017c58540af804a032c008822f0c3200743b38775085610bc2498495098a0cbc1bd80d9217e12743538ac312960c7c1b789f680cf00940658011045e002c30c816b186611743218a61003a1fb202ac0250196004411786190cba05ac619845d00d2019c32188610fda1fc45f386fd17320f8c4e483e1181e33c435d832f014602dc18784e110e5009e4308d9b1115007637e86ad093a3292001c0390042439c020802104da000c012820d09dd000e01280cb004e000c15289db0fca1a2400e8c0b167a14b4815401d8006009406589db0fc62e644358147003a1252010c041007200947db841f00420f5c0e2805504da284c525852d1e2e05440aa818d04822b3c045893105ee277405790c30cba041a02ac03900823edc01083d7038a01540208fb707ae00e401280cb03d615b432e816b1866185c058903a80ab009406580270c260154052800b1fd6033c3ef9154819f004401280cb0dfa294448690f301f1015600e80250196184c0b5802518660152058cb3103cd01566a381e6808b1ba471f404184f201040228d5b0cba02242118279157a033c01283591c3a09047bc83f8808b0104052800b04f200e40128a0f1b4a46c40818a670cba0f0c0138003117a152c1f6842702b20afa020c16b007201048d38c99152e00940658dd1004d010601280cb02d6185c13c8039169228fc1098667002230cc53d822f0736002c22e8c750fd61c143b18041123a10ac1b485450366054c55d8288808302148cd4039807201040f58f57185900e602080250bde08ec01c8045110601040f588cf004a032c31b82c900aa09b47ab886d12f2280464c8d4a80ab00e40208045110628240f588cf004a032c00882c90c6e280438d87170dfa266c607891b02e215fc7ef40458072010401280cb207e09dc1fe865d02d63edc7ab814b10da06a402a804515b60a7c5a04045802205ac01280cb0e361c5c37e899b181e01145e581710afe03fa021c0270006009406590cb1b6101067ab8041043230b2020cf57004e000c01c8025019622e443687bb19a608641368667002202945a1800a8073009406583fb0082010c013800304120a944ed87df0fca1bf43448f57007240ac1769190808708dc1fd8f5703d6082c00580250196010c1ad87470021010e0208f570416002c41180250196146c021886b0d0e00441368dad0cba05ac0a589df1101010e020851b01623d5c01280cb0416002c30c8823099617bc0c380431e6a00841a68605182a19740b5814b02363b14840801113ca02743f5806916561d8c18a41878416002c1fd8f57104600942f788711ce22c2c6d681b50445010e105800b0a363d5c2f78187008601e20c3c51b10460fec08d81b503aa061c1ff40b183d618248c380b084772a1c03c420b9eae010405289f9016205ac41183fb004a032c4bc8b5304161fb45288cec807301044fc895d0071082e3f88b990fd61c143f68a510dfa2f9c1fd8041014a05ac2148823004a032c0089191000627242008afd1e32346c0138069013a082c43882378a1e4652058c16b10460fec01280cb0bde09dc13c826d002230cc5a9822f06ae1fb43f887f313ca306c04c809f17ce1bf45288b990d120ffc7f288651cbe01a478c87b706260a84413404187b208642208237002200947ab83fb019601042b6865d02d630cc53c87ed0dfa304c0058237002200940658a790fda294473f87f30d121bf47ab83fb1f6e146c8028a20808308dc00880250196002c30c8f5707f6009c84b80b10082455427284ba8163002c0138237004a032c30c8823016205aa11bcf5707f61d1a111c65d00f101461778050843307ac1048026842707ac20c8b6c841b09b432e820c83cf00940658011045e3c446788d1d219d071620f8527150906561c988e281f3219473f8882809f))))) (q (q (q (ReplayFast.packedGroup 6 0x41c04340419a8601ac02040d38006017c477880911e2238c4668459163621cc05988891f8e37bc5b989d30f861f042ab8555055a1d8c5248563022610bc4f58776804f165c02389a7004d031e85f849a804f04a4065816b009e009c06385b701a6061a094c0cb02d6013c06385b7014a002c09485f50f86282c4e68d4509f627a43e58b99183a3f242ab855513b60ab42d587450266229c09b80048267032c0b5804f018e16dc052800b025217d43e18a0b139a351427d89e9183a15547e482ad0aae16ac3a289db0f962e64099813710d104ce05980268253156c47440d387ae034c13489af00be27344ed8d9d114d034e02f880f116a23a447888c509f612743a985f1121e0c7c19087cb04661d845cc866d1d8e1d0c37940c7800605ac06588e7004e013c2db80c7000623ec02f83d7000622cc4ed87e317321f7c5f387d911de127440688c312721d8443b8cb107c20f8c0a3831f00fa1bcc3368742818f011c2cb89a6810f017c7e38b1b10f210244344027804e015c023859700a642e2013c003009e05ac065805f0b2e321432d80270676419441f9059026604a4492808709ee0d2c1a783d7189e054c06980c700f606540d9c003050906562048b27114d034e001827d1405021e2cb8027008e029404380d3007a0e1c8a440878b2e011c29f40278b2e011c4d380270b2e321432d804702d606546668c4f02a6021c29f41958b2e196c82c80470b2e37dc29f81bd076629f2054c1270935009e2cb8c850cb6011c0b589a70a8214fc0a9808707ae009c054825b1405009e052865b20b20f5c27b82c100be002c2e18db1004e2c9c2f8807b0f9a090c344829f13a63b1c1814087990a196c0528cb3199a135c1bb841b00760d545e4404f808e165c2a081551531011e0528047009e256c2e99075130e05544af404f808e15240b580a50016013c0438105032a067e81e8d1e832b41a4082c00300be23ec4598877126e0a9455940878006029400580cb02d61524023804f010e091c624805f016a041440688fb11ce22cc47788d1126e3074152849d20022da43ef86ad0eb2050411983ff0802063605083330cee1afa082c08720d203bc02f88b511d2234c81e88f1159a253c27d849d0f821f2c154890f14922e640ac82331d723c248b1808f0d9a09ac042888f185204141224087831a000c02f88fb11ce23bc129849d1975013e0018047189215240b580cb00be0294005804f032a23ec47388ef183a12743ec8939010e31220cac0a50016021c0c6d069030f052c45a408784d6021451d85cc809f000c62480ef02d6032c052800b0b6e013c043880f11f623a44788ec710f217d43e587cd17321a241928b1b093644cc22d8126810f000c052800b01961524023804f189203bc2db8c1d0fbe1f8c3f28be713f62e6434485f5101a239c4598877054a051c18283d71186125424d8abf1962116c37981270e86087433e404f8b2e0b04242865a804f000c01340478a920294005804f20d2061c14185d30b2e31240438947009e03bc2b0854902d6032c05288e91146063402388f0831b203c02f849d09f617cc3e187cd14161a242588fb51e86060c32d82c11d1a1d94118882b07ae23120c3c04f189203bc2a4816b0196017c052800b030e0634834880f11d2234c81e88a311e2253c24e84fb159a247c48787c10f961f34199823114922e64344866d1d72458c12583250ac506362cb8340830f013c2a4816b0b2e0294005818709d60cc40c690650cb6115c4dd83ff20d2234a0c6c59720a5061e2cb85d30ca6462450f4047808e270441f404f800605ac47d80a50016152460e87d90e46158402f8597009e0a0c2eb8f430306196c83281870a760f1a0c3c29b01a210cc1b48960830732143278c30810f3fec04387cf1909013e001816b11f6017c052800b126e165c027416b8abe197c2cb86311e0e384c1c5853e82cf0da4218404f92c2013c4d3414b80be23c4451828711d1052626c85908237127c41340cb8aba032c29181530985041e4ed8caa820714a41f040cf80060294005893700be10aa065c55d211d009e01388b280cf0294005842f00bf017c78f80670b5a067c00586110b4e032c47481891e8e3bec4de40cb8196017c0cf8f1f00ce06ac71f40cb8006032c02f8f1f00ce165c2d3800b0c2223c447d89fd09fe067c71f82eb0afe179c4cb8b9100be002c3088f1f00ce169c47883ab11a60ccc06740ff800626da07cc36f1251033e001805f001618444698f1f00ce169c47888fb0b2e27f427f857f101e179c22b8acd17ba04fc3e0833509c62be2065c05f0016184478f80670b4e23c40cf8e3f05d6228c067800300be3c7c005861111460a7c03385a711e223ec2cb89fd09fe38fc087857f0c323a542f380ab11a6032c09f87c90f821f344a58a490d1225d48c5804b05c21b8467a817a819f000c2bf862d11f5032e001800b0c2216ba05bc003220102c600190fa815f164433987a2813717a46b7406780be067c4b089a7071a447c001805f001618440cf8f1f0682228c47d8c9112c2071c53583bb058206dc4d385e900ce15740c489fd204e3ac44478171124e1f1a033c00300be067c496800b0c2223ec16085490bd2179c4748db700ce174c83a88f109f617cc3e187c11416248c258824f02b205c47e8406780060e7402f800b0c22) (q (ReplayFast.packedGroup 6 0x3ccc31f42fd987a27cc349408d856a3d344f3808d22a10bd617e82f5107d0d9e0c885cc86c70c0c1b0c14502821e42148c289052220e406c869286bf1d8c59b426384d61f0c3e089a314920f8c200807b011e41fc0a8826284c31524029826080af01f414b405380a6015c8624261804e09840ca81ec84c31524055c3d703da00441af85ad1c7e19347658dbd015609840a8860b02aa1514189803b029e03ac022435f990a196c82c8df70a7e054c0de8371007e4224831435b88be00221acceb910d90c5e2d3854100a20d6482c831702aa429a1accf7f0e9902861d083390e6a1ce439e86c1014227ac66e842c86af0ce404186b70e710d561c0814109221a4c229842a82331a94395811916ba3ed21a7c90b0f82292476b83330f962e645938abf1aaa19c4352434d92161f2c5cc87c909f62c9c3a9831f157e0cdc1a587390e6601fc339883303f10d2e19b86710e690d16735890a8193197c2e580c919090d0e062906518210d066aa8d00842b145c725402b8b9a08547dc4029805600a209cc0d90271008e3088022866b17ac48c40e180be038206fc05f01bd0c76214845081d710a407540e9885203a2076c42901d90c4e21483768017112c00540e381c6002a072c0e500150c16223800a85ff112400542fd88fa002a17bc37500150bd623c800a85e30dcc00542ef87b2002a176c61d00be188a171c61d00be244a170c5b700cd046e2f5811a839f18540e7411389f232ba017c611022500a6014802e8297052c0cf42bf8c2a12ca04bc2dd012d0ae63088de48473185411c42b78c2a0bf2158c05f21510386070816a855f0d7c0b540df81be0242132d11701ad041608281e6814b029413242a989f60aa214ec61508e50a5e007882a801b00344144295807a0ac2146d05b00f10a1e28f8fae802b00540c34285931a01e2141cd57038909f67e1816a84f3444c0cf42779e62067a139cc8b00f109c638a81e684db240c0b540c38186017a0d6c01f0a3e06b212ec445001506b60c5846f035a3abc5af425b8c2e190a12bc05f11ee34940cf4003800615f20e8c00303a1094e001894c8497000c49b42498006094a122c0031099090600184348477000c52f423780062e42111c00322b90876001901e8433000c819421380064182108c0031249083e0018afe841b000c5a6420b80062a22104c00304f907ae001888c83cf000c40641d5800619a20e2c003114106de00188f4836b000c332419f800623ea0cac0030cd5061e00188d082d7000c4614103800621da06bc00311dd032e00188e68153000c29a406780062402020c003008223ec013807900be019c22e808787b6002a033c02700f2374404882050006230c01380791ba2024413980478746002a020c00311f6230c0138079101a017c2db88d1126e05246e880910082002c02782ab008e00ec1bc83730ac62d844778d4f00aa1fb43f5875d17ce27340814055987a3e1c33e404f8c462da43ef87d9028e05045f38a51133611d41f184011aaa29547c3881e808f000c40682ab19ca0b043218a530fda1fc45f38b9907c2458c24983a1024d010601380791ba20f940484027800616dc052800b0b2e032c0b5805f008e013c013804100ce015440688fb11ce23bc4688937118602a40a481330632021c1f04055814a017c00585b7020a035c47488d311e2231402a8acd0a62007c4ac4105801e201c404880109f61d4a06bc0d7117e32a445c885d020a22f206bc0d71996116422d88cd09f62b344e987530f861f2c15682ab064200145cc8127174d035e58d80cf800a26ba054c003014a017c00585b7101a23ec47388ef11a224dc4618133029214c404383e1063e02a43ba877314a227343b1896d1c46245406740a9800620342498b0b079221dc002801f0eb210e41b040878e96268c5f38a490ee61f7c4b684931c46049a033c00300ce23ec47388ef11a224dc461849d1abe269c0484067814a002c7e385f10f861f243e087cb1416268c3b189d9129629245cc89e9010e23a4469903d11e22314033888f157e3b5c4b68cb11a3627ac19986c4810f3f1c2f887c3141627a43e58b99139a268c02f80a9010e233445f845901ad02a608188bc810f3f1c02f89d305560ab42f887c3141627a44e689db0c3e1d8c2aa849d0ac6243c3678d7f085610cc08e8df28083032c0b5804f004e011c2cb85b7008202cc052800b0b2e05ac0658047004e013c06985b70082021c02f80a9033d04a61b68432815304a440188cb10da13ec56681471636274c3e5913308b60ab41558b99015104a622c8b1b0ff221c424e8105959a04cc3e181132001021e05989a70209010600180a50016034c1ef805f008223ec47388d1126e2234001849d101a021c03989a70b461d62043c133010e05242b186cf02520ccc76b875914a227343b1877513b610bc8c780dc8253174439686cd064604a46ae8f6b12d90526156814516d104ce2aa90011bca1dcc6b041298d9a1744093872d09260c8c24b8774810f388c4888b1280e7100403a89eb0de21d7c217406b866605243ab40419f8e17c43e18a0b13d21f2c5cc87c114921f244a589d90ec6029400580d300be010447488d3207a223c24a849d1dae25d475c918f09260514215842f066601cc1bd86c480833f1c02f80a50016274c14f8041134e3f1c2f887c3139a) (ReplayFast.packedGroup 6 0x225c712889306720ad4182434595260ce6783800b05fe384c62341d783aa008400e827d0672075c376808683af22e423181d68673007413e81d500420ce41a288950afe0c9a1a2c01d0042075419c85f30f82248c010801d067e2f2c0f888a6867322e42318c77114e030c10241cb935a00840e58bb5116207c401081d51266075e061863e839715fc0e581d7064f064412641d78bea1f04491857f03ae0c060b8824c83af0d4c0f8904c839715fc00e88c11016132c010861d1266233c0e583170be20c043e487c10f960dcc4ec8a4917320ffc68d83310f3613d40ed81d702e2062c0ce888a862f13dc51781d0860315fc46088e51016132c2f887c30f921f043e58a0b134627645248b9919620ffc6a88d1b066213d40b8818b11163b4c2d587350672364c4a241cb86a6227c32185f51aca17a43e083af1246072a15ec8cb09f6233215dce4f0f490a264ce88ce802f18542fa846d141a1f0c3e08d650ec6266c23a8b211c2a005a137c61508e20e9c215424d867e13d2112c30718b60c0a111c51f041b062c71c409f8dfa09240e286ad18e2127c04f403d923a078c01e9062802f19cc08d8016840328f427641f1856a19846e781c718ad07be40c88330b8903de48587cd0d121f0c4d18cb11072209418180f7164d078e48e838c839f1a6c1c841cb89fa31042c741bb9f7202320d6c8f305762a520b9c2c51bc1053e33d84a282830d8424d41359616040a091c49509260cbc1e68360823317d43e08a4907fe0ccc3e686890f962e643e18a0b0232048c0a08a4c82570514540411b862210aa075c39901ca1662047c26f035900760958e13089a07c400e40458f861f043e687051336248c524868913860c0440888eb114a22dc46a8285045e109430c8289043e0d7c48781cb02350076095813502e60af40a783f10022384c64482b5003a0c9c0d185f90f8229242b6856b062e06ec0df80eb1dae3ae4198808f0446011477441a383a20a1c033417385de04ac70983d706f20ad414f801d0bea1f0c3e087cb039e1d8c4cd8a491732068c2b6817303aa22dc46a85b7058a2f4c10f8147154e0ee424c41738c2a1c341648173075e30ec45441cf8f821f344cd868915b2068e4368869167e21ea0b9c2d305a20b2434988a90e7a073a09ac12b1c2632241bc82b5053e007409a801107e20f5c0f1848121a6068c2fa85050f8229240b981ee83c7078c2fa87c10f961f344918a49140e1a243418301060608940a38141028a42fc433886d06b221a408d850517fe093430c890e83c7390c43a4173858605ca0d1d0cd116104d60958e13056a00742b681d507ae15d41788c330bea1f044cd8923138621ec45288b7158e2352095cadf025602246448135041a0fc40e88637048605642108d43003a18d41fc81bb0a920c642fc83c70f921f0444d88e5110e43245de89d91492408c578819d1aa208040d1412b95be04aa0b9c8691cfe22a20b3c49d0c320d12095c01d0c6a3f3c6bc85490ad6157c045816702e6090c11f815904d207440a985f91c061f0c3e587cd14162e643448f2503c60f2c154887111ca221c09588ac879723b44578889025621ca0f1c0110b4e078a1e4c3130a8d0f1e4c784b6878b3dfc51b43c185823d3461943bf89f623aa1dec4e1049d0eee475887b1122087c63e43058c2a270c2368e72852b087c615428f8926087e22c845d11a9059e31a855f077d02ae89088b0803b059c2b680ab053e0ad4709862b191218a404883d7064e061c0f8801d00220fc41258317037e035c0818147036e079c0f58d07043e1c6c24c8a5107920ffc1988222803b384c2b6862b03e2040c1eb8187056a024414f801d00f107c604483c083c7151c7bf83128157059c1068c8915be078a029c0530155078e06583f1036e00446a18103028e079c31a8fcf0a9215ac0458243047e0f5c0ac8269049607ac0e8815102a607c41138a71079202440f18a010e361c745ef8bbd096e2bc418c857f07f2151c3e983130776088a106c56d03aa157c319863483e312643d58bf483c70b04853865b0afe17b441a85c6837f09a41de41739f9e022c121823f02c208220b3c1670ada32240ea81bf15be02240b983c11c2505ce0448637036e032c0e286350a9210840598acb07f207ac0e881590632089c25b878b14161bac34487a7051e2aac5fa8b4702e605dc1e5882c837f2b7c0e281bf01220f5c081818704961a1a0dfc2b5148e3f3c2b581f1011608240b0907682cf15b40e283f10abe01e41e28089078e0c14568844f0c561c4c30a8a9308ba07ac3f687eb0dfa1d8c0b38091043a16547b081e30419059e0df829518ae03440b38fb2878f02241e09062878b0fc403c8103038a3be41e1c3d7030d0f06193897e877f07542b643bd87ae02cc54843b783223c5a17dc2cb05f50ece0e28091049237021d1caa3033d0e860b588bd10ba2b921cdc2f10a890e660718c82872704bc12e42dd85ba16340bc877882c7058c0c2c1851fa10e462c48648871f17fc61f86490c7d0bde2d482f6871b14fc178803e813f027c04e8244871712742c08cee85ef0bdc29f43878c2a3bfc7c384771e76354439b4383974207742e842678a0213fc0f5412d825a099a1bdc26b15ad0dde03783e686eb08fc121816d04110dce1c1838512f63bca02ac99b08ea01521b8c5e908ba))) (q (ReplayFast.packedGroup 6 0x30cc4f688b6805b002c014855f003a0ad4523802d118e2c9c03d8e9102a60a6c62b810104a20c72016c02d056a002c00e803d03e226b430a81391f261b8c0d6403d8c2a17d44d687c319aa1d8c182402d8052002c2db801d0c3a00b440888c711d6087c22d845f050a17d43a98b2703e21f2c3e6832100f623cc5cc86891d22042c0ac82a90f360c940a983c0805b1174005c00b005700a42919194801700b4065802900b606f406b849d00f2075404882c9048e157c01e825b0fe61a2400582ff0c6a0a7c56d8111020604bc015825b0fda294406b861703ce061c3568a53080208cc0c6400b805a01e4014805b03aa0244164825b0fe22e642af8e1320c6002c585803f03ae040a02dc02d00f200a40ea80910196072c06b849d038a01a4016803d810e092a016c109003a231c47582850be21f2c5cc87c9129600a402d81d5116e06f4479807705820b1c162802d1a3600f40f281c909260e9451a403d825a00f42bf859b04a60bd40b890a6807b157c01e402d83aa22dc16282c711d60a142f887cb17321f244a588f30b6e115c09680af146a0eb433e81c90e8600b40a286f2815f0ec4057412d8abe00f4096857f02e2094a03bc339118e23ac14285f10f9a1a243e58b990f86268c50588f303aa22dc04d832500ee04fc3158b0b10f609ac6f1413f91d620442af85b70c3a418c1bc82f10f363ed418c903680ef23ac14285f10f9a1a24479832503aa22dc04d87c912961f0c4d188110abe16dc30e845702f2094c51a8171075a04b409f81c902ea01da096c55f20c604b401e82f1072616620bcc339050a17c43e6868911e615fc01e800b05fe18ac01f817903fa0c1c0a3887b03af09ac27441798762078c09fc465010e2352084c02900b6075400e81092146075416488a7059207540de88af159a1f2c5cc87c113361f244a584fb05a60b44160855f02f2346c0eb8639027e28d40b881e5025a00f42cd82f5214d079656687cb1732346c8af81c8825b157c831803d05e21664096825c83af127427d855f14822dc42bf803d0393002c17f8ca103c5044e19281e28213044c084802903aa157c30e85f50f821f344cd868903ae185c5da8e6501360b644f98a290afe00f400582ff007e07240f180871195078e33e827109f62b242b141d78f9a1a243e58b990f82266c45687ff09f60c9456481792306191c68d858b0e060d8a0bcc08721c1044e01481d5037a044c457412f85e20bfc2af803d04ba16640978dbc822717d43e0899b18ee021c823403da0c600ec01e41098052075400e88bd114e06f445f84fb0c2e2a3423180871171016e01485b7003a187402d8811118e23ac45285f50f861f043e689a312461a240e588f303aa30cc45b832521e6026c03bccb100ed026e0a282a3060501de006879b0551016e01481d5186600742db81cb00b6187408985e90c2e224c45687ff115e17d46b884fb0f821f2c3e6809b13362e64344817915920c9403b86471a36162c1b0810880ef119c2348076822717d43e187c11336007401485b70396075402d8c330226075c87181e522760bf40f1876483cb127426984cd11362e6c4ab41e3845e08cc44d87fd0ce213ec18f875283af224c45687ff0bea13ec24e87c305ba2a344d1846708d219fc48780019ca20002089c89d115e17d41178fc10f8211a44cd89230575016e44a88bf055e0b3c3e187c10f9a266c4918689114e3f3430b885b21e629e416c8e650762016c33e811283ab157c07582b5148e0a6c00582ff228d072e01481bd8abe1654718854105e2418c00581bd03c506ee22e861504720a7436889af01e7268c079413995262252089c1470dea0892085c14501f61bcc18483030e8607ec33e402b80560bd2084c7030bc208a2061c61d04fe06ec16080c281e71d8c1f183f3085d030e19287030605027e61e8765091e01d424c8147103d025e4d68f9280ef012c1b086f7044900a60ea857b0396025c06b809f003a05ac0db81e70042032c03380c30212185431f838b0fda1fac3f7837100ee2f7c5f38b2d02261d8c5de8a310ed60f9c2158d17005209bc0798311102504260ea833881870754010845d0671025e0ea81d7012d027e0ea857f0216027a04bc4cb013e072c06581b703ce075401080c30672117408487eb0fe21d8c5cc842f08562c2c08181e503e225c404881eb06ce38140e282490766153c04b813883cb11743f58763085610bc3f68a5103ce061c61d89eb163904260e5802103aa0ce422e8eff0c8a061c0f88090813f072c0db80210b02035c2c485870afe032c00e81d51e0e030c19c845d03ca1fb43f587f10ec62e642158b0b06d2040c29f8547123a15ac0198109214a054c0aa9077049a027c0c341e5867206dc2c080d70afe2a4c0e2832715d1072e0ea857b0395042e2b2862f12fa042c2a0853f03ca255401f41cb8396019c0ea8021003a0ce415f8d630dd90afe06185f10f821f2c4cd8b991a520afa0e5c1d50396075e2888394839726b401081d7176a0d140e581f11159072e0eb831703950d1601081d70396075418b88cb1dfe0ce218bc1d500421414376833883af075c0e581d5004215fc2c38345062e0afe2f887c30ec6030c19c8c3d1e1e1174551842f0b260afa1a2c5f506a600842bf81d5068a07540108dcf06723c3c44943538f861d8c01081d5068a) (q (ReplayFast.packedGroup 6 0x9c008800900561f0c4d183e300f601c40f680530c52189c48e8243214a054476580ed029900b630c832f13460f8418f83e3139232c45248763157e00b424e85d90eca08cc33886930d4a13640f7812b069500b646684591dae3ae46868ce301410026000805b0016009c008801d118209f445385f10f861f243e087cb0f9a1d8c5de8a0717321a24197800903da01441308053117e0aa41da8629123a056407790a521b6090c435902b00f6051c58d913305420d6c05f4009865e292430c88011172116476b8a4f092610ac06d83cd06220e5a000c00b004e004400e806f0002201c47288bd1136120445685f50c3208bc3e187c10f962c9c3b289a312462e6405183e1157e0cbc0468d2f029d0006037800b003a02940058027002217d43e187c90f821f2c4d1876313b2252c5248b99196227241f083e3157e0c7c000889f0506224c197861900120fec016889d093a1d94119867106961a9451a402d8022224c30c85a7067e42ac7588aa506d205c443e84331da60352004ccdb112e2c6c68d8d5500b900060058011004e17d43e189a307c20c7c3e58b99157e0f8c4e48cb10f9a1a243e089230f92252c4ec8bbd0ec61c1431b861d007a0fec0048067005a0cbc036849d06de0d3400086930c0e28d403186190da21cf42bf82c107e6196c22b84dc80db0c7c49188af0c32255c7c282c3013600a403682a1052d00b645888ed0c3208bc65640098016004455f89a307c60f844e48cb11416009c31b84cb0b4e02ac282832f001200042f584a709523954016867d105a01fc0f740098b4e00442f486191f52093428f817102aa21fc1278f61162a3b4c16580ef001100064d183e1063e0f8c4e48cb10ec61d9411780010da61cfc1f98128815722c41808956807b17d43e58b99157e1f0c4d189c90f82292449187c912962ef401e84fb093a02ac197836f0cfe00040b388a908b23ae404e834f01f102ae4588619015500f64d183e1063e2afc1f189c90ec602bc282832f018622a481f8fbb058600f2061ce7f1dae3ae4095809d06ad02be4588933119e18641178d55062a3322052c0270022230413e8895114e17c411787c102ce248c52488bf12ae169c0b88eb106623b5c12688b880df002c0138011003a0ad40d58e3f00de201c47288bd113617d43e187c90f821f2c3e68b271346252c4918a4917321a241f08abf065e01dc1fd8e8b0306019432d806711c60b04051808d00c60c2c1a5408d8bd60c3c1de40638146265c26f806309c2051c716831b10320c1a03bc3e1164e232c22c8e7f02563c24786834080df01bc005802700220ad40d58e3f00e20fec745818300ca312c32d8067107e0b042f88753073a1f0c3e487c10f961f3400783211416268c5de892317321a241f1807b1d22056455f808d113e22741a6849d05520c9403b408d8146029404682a8814b0e7401388ed005a02362a48342805b12c42f5869b005901de21f899680e3002c008801d15d101be005801d112a01a400e800b004e230413e85f10f962e64008832f0f9a1a243e4894b177a200415a81ab1c7e3a2c0c1865b0582019445f836f064a048c420845f0cfa1b5c037854d106605042e08e6280df05741d04065856a06ac71f8e8b0306312c41f8065123a0d0a034cae90021019615a8c5d02a203f46da405b8016007415a82e7014a023202bce2d00ad00f607b8e45005b3954349402b834617c2014c22f02e61edc14580db0349002e01580290196002c00e802902d601e430a845d005a024478783650fda1fac3f8835117ce1d8c5cc83e307c232c4217842b16160c7c037839f06da020c35b8740805b002c00e802902d601e422e802d056a39d43a5877107c62c2c03d8967020500a600e803d118e00a42af85f50f86268c1f0831900ca002c00e803d118e17d43e189a307c21f2c5cc8763164e204401488eb19620c7c02d88b70c3201a4215842f09260e7c1b6806f05e501a630c85f50f86268c1f0831f19620a143e58b99157e1f3434487c1164e20442db821f08b6391c08588f3093a243c2ec80710d5e1d0c09b808280b7007401e800b118e17d43e189a311d632c43e68689164e01ec408802d056a08fc1358269077621ec33081471c5a030c479404588ba18543e187c10f960d244d1876313361c3c5cc8f0d07c210ac7c38983061a27da01ec02d001600a42db801d0bea1f044cd829d007a1f044cd87c30ec6185422e89c31e1e0b0445389e701a22c6c52783d510d500f622e870f1e1e06ea016c02d001600a400e86c9008a01e40b58219038a07ac22e8a930c2a1fb43f587f10dfa1d8c5cc842b16160da471885950b32087401e4045805200b400e8045118e17d43e189a307c20c646c54045808a002c30a802d21ea465427b872e808b00a400585b7003a17d43e0899b02720a7422e81bb0e1d00b600580290abe00740168619008a01e406581c508ba3c3c034805b0fd5011630c90f504fe00fc46388eb114a17d4142822f164e1f043e68753121e248c3448321093a028c04d88f3052e391c150804480b71d8c1058ee0807f16dc22e86150bea1f044cd81391f261b8c1a4870e805b002c00e802d00f205ac10c81c50122117430a8a93056a1fac3f88763173210bc58580d113ce337c17c803d821e1fb437e8be70fd60d441f180f30146066a016c00b005a) (ReplayFast.packedGroup 6 0xafa180c57f18a10bfe0d98693151616aa078c2c71d7203c454042fd825a03da17cc1db04ad0bde076823b1ef50bd62cf8ffe85e722bc6f5887e809f013c0b541ad8b2a081a04fc271134603b40ed81ad025e0ffc0918f0d09a2027a16fc7c3139a00bc60e42dd823a0442029c9e11d1641941d5821c8053014c014409f80a6027a04bc053012d0b4e0298cd480ab014c02a42c780a6293a162c0531975000600083a28587014c1aa42578002095a15fc0531519010600080408293014c0a4413380a604ca039c05300e5034e00080d2857700046a242b7800243620a5c001029502de00080b68163000405842b580022e5a158c053091d0abe0298348842f014c10b42a9800236da0fbc00103ed018602980608543014c4a8429780a615e2148c05307a50a2e0298b68824b0004092428980a62dca13cc053225d09de0298a4084e3014c1f5426f80a611da132c0531e55098e0298c3c84c3014c89d425d80023dba12dc0531641094e0298e1484a3014c7fa424f80023a0a120c0010481090e0008ec6847f00046d7423b80023d4a11cc001047508de00082b08467014c4e94229800231e2112c0011325038600080e083e7014c0f9421d800208da06fc00101bd084e000826484230004888420b800233da102c053166507fe0008278837300040dc41fd800245ca0fdc053040907d60008ec083e3014c8aa41e980a63e4a0f2c0532289078e0298cc083b7000482540ff800203fa0ecc0010425075e000821083ab000474341cd80a640ea0e5c00121c9072600090a0837b014c3d241bb800209da0dac0531c5d06ce0298e58835b000441b41ab80a63b320d4c0531f3d06960298dfc8347000473d419f80a611d20cec05313a1066e0298e9a832b014c16f418d80a6243a0c1c0531a9d05f602989f282f3014c3e8417380a61aaa0a7c0530ec905360298c748283014c594413f80a630fa09dc053145104de0298a54825f014c52b412d80a6267a094c001101d048e029863e823f014c320411b80a610ba088c0530855043e00081b48217000445141098002067a080c001032903f6000887881f3000446240f7800223da079c00111e103be00088fe81db000446940e7800223a206ac0530c3d034602986208193000444740c7800222d2061c5570bb50306029855516e502fe02984fb0be61f044cd87c91296017c3e19143093a282c4e680bf0f9a1a240608eb305a645140f482248183014c27d8d4900c902fe02985570c42076425840af80a617cc3e0899b056e35242b140ab800206a417580b081530554126406f80a611740378ed6814b014c2a88b72814711b457e40a185ee3df2046c5490b2a145c103407f919e01c60298a49133611b477f847508ee3e1c2c7406f82360e1a036c29f1822071c1e285b480cb014c203404f8002014c03c819f0496013c0c3405f80a616340ff405d820a016e02b85f0801b26447da81db0019016602985f50f8229244cd84770981015e00287c280a7000402f403b808a17c200ec7c113361f0c22e8615187e0e3c36880f28033344c0be80348017233c23682891ef635945848203075e047c2c7400987120c4a001c4d70756104a000c00b00e2000c000856500a50006005801d000205ac00181c50012024412482c30032035c0139195036e13dc01d81eb127e05dc11386fb0dfe268c4ec83e1033a0c6402c403b800614ac8ca40198006002c2b2802a80130174001c0710016004400e800102d6079c065800301920144130805b036e019c06b809103da014c48e862901de4294004810303d600643ba877317be2f9c3eb877b00ae0f8a00cc227028e2afc24d801915e217b43d8883520bd00661e685850d4a1a5c41c877b2072341a004c269047e002486d40038016004400e800102d6032c03883fb03ce071401d80d7093a009c0db806700320244124861905861a9c56186ad0eca1aac0d9894312960c8418f87070e361dd43ac874b06de2afc19783e30ce6012c349829100f6019439c86ef1072000c19b81cd027628d47c18964803300ec005802700ce00040db80cb01ae127400e816b00e20ad40d58e3f1d16060c625865b107e0b0403681eb015245d4113833b00fe106c61283431fa200640ac854900dd01fe0f581030412280411f80c10e3501b600e806d056a36d40b085fc80cb07140f3810300fa13843d6403b800207140058011019601c40f3802700ca169c0db80910c320b0c81281eb03a2089c19f824d215605c40aa83691ec2150401d854900fe305c22b8c85085607d43b387690eda1b9c5de86891da61e4a03fcccd062501be24584b080db09d45a8400980f605641f189a512c900060058011003a0004004856500a62ba2031c7cb17321f0452484591d7204ac6718d550d6100f613485128013000401e919509ee2a8c3a9807b0632002202ec2b502d2039a01ec01d001600042b2802b004e230445f89090f82248c01e9195114e432c2958eac807b0ad41a1402b8b4e15040aa8efc80133e648ac89bc8003002c008801d004e000402d8009100e239445e88ad00561f0c3e487cb0f9a268c5de8b990d120f8c55f807b007a07b4028826100a6019c47183b50c52247411f80ef214a09a4063909905421a5a01ec01d0016009c0008009117a00ac3e58b990022232c22c826313550026000805b0016)))) (q (q (ReplayFast.packedGroup 6 0x9d428c820c82cf058420b414f8fea05220a6c0470005046e4008117918e22f405f88be81bf053440540c7917e13ec45e409d8ea6003c02d4051863a0144476409389fe4022028c31d201100d614f8232805313ec2678f3c8007000c014814b006900a601a80110126031c09480030996039c028810b045e045c07b81ff12161f0c3e487c10f9a1c145de892314921a2406f80ed031a127c0d182b71f0a05c4014809d1d620a8c3bb8675066220cc72a846b07fd037e08b800301be00d208bc0270069014607380110252132c14380c91bde1f0c3e087631492014407684591dae046c8148110815f0b044e14035812603bc0638003006a144405781170216075411782f7067e35ec278857f02e2081208bc003020e00d601a8093029e03dc073890b0f82266c0778f0f018d00d6049814f01ee039c48587c11246266c07780c70006045c085891b006a15fc0b8824d14f203b208bc093029e03dc073890b0f8603bc3e0899b018e376c3e686890252000c05380c905de03e40e48c77044e33d40be8307022e1a4c1408838829f024c07781c9000602bc7bd8e4701d902be04980ef018e02bc2fa40a3814623e20a6c9991e49026e087808d01a9024e00180930136052e00885110b4e313477e84eb02aa0cf41e4409b8006024c22085f50f86273406a8549177e0c6404d41198a222ad2086c4af0a920372083c511032205a449e8efc81bf040423d4093812617d206ec5f50f86273406a4093812607c203fc07f11f1029e13482228017002c47c409b8bea1f0c4d189cd07c243e415288a68127009c00185170136024c2fa87c3139a03542a487c11336029c3e686891866043c00185950bba086c64940a7916e43840a6409b821e000c2fa87c3139a03542a485170b2a16846e385dd03c208aa049ce47000502260c489bc80c70ccc3518521233d00e62fb87c30f8200e40a740599346044c00288c08073248c524810c8007094402c80110006018c09480f3018e03dc07e84ff0bf21f0c3e587cd13462e643448243007203e455f8e2d065e126c1ae89888073018c001805904a2031c07e824301e603dc27f85f90f9a1a243e58b990f82292449187c9177a022401c840d041500e607b8011012603241348038812704a4116408980c6016412880c701ee03cc00880e70112042c11781668113018c02c8251000603f407980f709fe17e400880e722660f7c3e58b990f8229243e48bbd02520c2c0768eb908b23b5c095896d06663b5404981190cda07ba031c063011217d43e189a3139a03542a4809b02da037204dc25100b2004400185f50f86273406a85491f921f0449187c91296072c080821305b2026c05381ed06d608a42bf83ab0f660b0410e40a78bea1f0c4e681f5020e2c6a04dcbcf1161022602c801100c60cac2fa87c3139a290c60e406384a2037a016c933119e227c57e88748007094402c800301e603dc27f802d00223e9401980f901fe075c00087cb048e026c5cc80ed157e018a016c00301e6094407b805912121f0c3e487c10f962ef44a58b991492039c07984ff018e004404480f90296091c153802c8113004405981d704d60a9c3df80ed02a21a0475c400384a2040413b827100b2004401981cb097e1f0c3e087cb134627343b1892314922e6406a8549011232dc7e484ff014a000c08990cf020e0b1c16f838313d6128433a400388360dac71f80a702d226f400183470985022606a854904d6026c0088fc9020e0a7c0889167047900ce195808908420fe44de80331f310aee405805b118109de138825122ee07c63e189cd03e10376263831913b60372138c2511f4a037e0338bcf01bd094601380588427072c2fa85030f86359c43f41cb93620aea06ec3e1114d026e135856880b3016407980ef03920bf406e80590136072c2db80f30d920324281803a81bb0164063809b01de03cc36480c91bd602be3e0899b18ee021c0ed405981ba008406e8059015e202445788ed05b617d2057c0dd00b235a43ff88b109fe04b405281a105a202ba06ed09f04e2026c36481cb1ad201643ff88a705e621fc3e187c113f6140c11982891346266c15582ad13060a7413080af0c0e13241c286d506ee03720e5cd8d0135016613b8021042609dc02c8c33013604b4458889f179e140c4458fa5215a21d202cc27104ee026c04381cb063a17cc3e187c1134627344cd811304a22f3c02c431d89ee140c27f89bf1115016645488b104c20162128cd631f99072e04d808704ee31a42f987c1133609444998581039509de13b909e85b335a443f42778136043c04385f50f861f044e6899b01aa072c2a4857f0d92081e291820684e335a4457403b81f200ec07741139392200205dc0bb1115026e04d827701e6031c07780e709f617cc3e0899b03b631da04dc3d704ee03cc06380ef01ce03e427d85f10f821f344cd868905b2399413881c90136044a13bc31d1f8e45dc3e18a0b139a27a47ac907b21ba12743e189cd01aa15542ab87cb17321f044cd87c91296285c13b80d50fea211218ec1970bea1f0c4e68f5920f613ec4e680d520f6152c7ac8a0b13d202fc86e431b877e23ca18bc2ad04650c56080895a80b306ac0d48058862723e47fb88ce86230404029430f893a44a40b987d8861704040f640a3919e21d4051889e80930ea402443098582) (q (ReplayFast.packedGroup 6 0x266c085801101de04dc0ed80250016005c2f980f70f82266c00880ef047604b4079811f0afe30d200bc26b00160094001801700a203bc01f804c802f002c00b8247004a03dc05a801101de021c07680ff0f921f040cf8bbd13b2266c129825b0cfe1a4436f806f0192084411381fd003605fa037c1670005005e135800b004a000c00b805101de01bc026c0ed01fe11b43e082bf14920132037c00b0006009400b805101de09ac68585f30f82266c0574017802e000c13580870182002c00880ef004a0be200bc025001603dc094800301ce01dc02880ef00de03242f98eef044e1f043e6899b0d12094c14e867d1066398c16080171f7203b2037c00b0006009402880ef0ec203b4236806f04ad01de005802500ee03e407380f7016a00440778083019217cc11387c90f8227644cd8253007e03b40cf825b0cfe1a443a984ad00360452041c00b002203bc01280e7048e03dc0cb808701da03fc3e487c11296266c0cf825b04a619fc36f808f04ba03cc0bd8b5880ef000c00580250f7e350c15982ef00a203bc0a885f303ee17343e0857f036203b2037c309201d0166465846d03d1014e2d389a680a30b9c6de8e3f016d011e1968f42803f009400f80668077225c46682cf025900a647288ed0aae20f200fcfa5003b024c05d401584ea007c4d385ad1c7e41940668b92801700ec83480290076011c005801500a2009405a85490bea1f0c3e089a3139a1d8c02c899b02260bb42a88553010601bc015802080170094014803b00a6038400a805109960404001827f00ee13dc141837d0bea002c00e802080ef0094014803b00a6038400a80b50be20aec3e187c10f960b8c4d18a49173201dc44d4053807641a401d8051004a0404001854900a600844b881d10dda15fc0548540807700ec06e409784ea144a01dc097004a00440108029002a17d401d819d0f861f040ee89a3139a266c0898fa1055e0ab417f4097810e00940088312805300cc1778029004a07442f987c3139a3074001802500a2005401481d10a923b8c119829f1596054c42190b0802b01440128101000602b41b380cf0042025c7fb8014812f037c05e800300a2025c012810106ce033c010826b0be21f044cd89c30a2a0b042bf81931fd1037e02880ad06ce02f401280030202033c01081d10be208cc3e0829f1ce902f6028826b000602f4060c169032208f40ab829304bd02f60018051012e02b41b380250202033c01081d10be21f0c4e68bf90143152405040ad80a200940474051804a02d402380bd00a2030405685f520d21f0c3e589a3139a1d8c02c8b9902260bb42a8855301be03d4041c0b5164e03ec01885d10e821acc681808281eb22e445f8895087e1e7206fc87d111207cc44140ad9f4a02f40608047004a019c2f881050f861f043e589cd0ec629245cc80ac818301440238025002200842fa87c10076266c16781cc80a3000c0128101008e033c0608fa500a200845f18025008e000c08080cf01820dec1948047004a000c08080cf14860302067c2e7087a2e2c6de91348183009401080471fee089205ec033004a011c2fa87c105de1f2c5cc8a490f861d8c4e68a0b00ce037c056c025000609fc0928c1d058e03c4176845901ea1b540ee811106fe180a023c0250202000c02380530041011e01f80870bea1f0450a803a807f000c135884e80771f044cd87c3139a00943fe889f055e06a412981ab05fd009601380470b6e009400180ad0192053401d80f301de00cc01f80f905ee042c05e8b2a8077140c019803a8173157410340ad84ea1492037c8951c6a22e2023c025000600cc05a804700de204406788c680df000c0128047007e00cc05a85f50f861f044d1899b0226001409c403f8ae20dea012c03f00de03e40738025019237bc3e686890f82248c4cd80ef016a098c05c823b015a042a05cc03f00de03e40738025019237bc3e58b990f8229244cd87c301de06ec2db8003013a03cc01d808704c2027a037c00305de00fc0738025019237bc3e0899b01de019622e81fa80b722fc14e8064807f00942db80b5007e2044475827311220a343e187c90f9603044e6876313b22e6402d82ef07ae235410f8e23051e04ac088839f024d016e0608811118e08dc11981ab01861a3c3a29157038500fe0878025029a00fc037805b0a2e41a42a481ac80b702d47e391770f861f04505899b13d2016c09c4065855a0192037c03f0172132c1eb89ed0bea1f0c3e087631336292428a863d00de0b4a05ccfc722ee1f0c3e087cb141627344cd8a49173227a41eb89ed0a2a080c31e82d3183a07a48a980b8807f000c09f803f013b145c08d403f816a3f1c04e803e827f09ac6a1829f042a3f1c119411b85ea025e1728dbc80af3fdc441403f8be21f0c50589e90f82266c3e4894b139a220445e88bf04c609947bb80c1029e0192012c025027d00a613a8e1d053e0672012c14d016a02cc014803f1022231c02b8024807f02cc01f405d88ba025a014c14d0166065c2db80b5048e05c43b0811b020a017400282bd0eb21fac18d89c30a2a11b41378d51040600a4350413f81ce03bc05a80b301f2068c11d810b0bea1f043e6899b12461a2409f80ad8276047c0be80ac834702cc07c80ef0b6e05c43b080f303b613ec56682bf0f861f043e582d1133629245cc809e82e3) (ReplayFast.packedGroup 6 0x38b40f740238b6e000c002800f01f2002c2fa87cd0d121f044cd80ef0486011413180eb004603cc01282c105323d0c15982f116c1009608f8a770379008e00280ef001e03e42fa87cb17321f044cd804514921f244a587c301ce017c043809e801f000c007802b00460014077802b004a0f5c11d80ed1ef60bba015c00501ce003c015801101e6127407b800b01fa242c3e58b990f8229243e4894b13b21f0c5058129000644cc00b802f01da032476b812b1d723b544b68333031a01d4362402f8022002c07e8003002e03b40df8028805703dc48587c1133603bc12e812307ae076a014ce7f0215006e160900f0475003e1778005004e03bc00585f30f962e6422e82b4800b000c00780050036008e00880530b4e0aa4648900b05d603a200dc027001f006c011800f0be21f0c4e680d5000a000c05080e504660a7c6da401f82c20612007c00f003d008e1eb82ef00460a22012c00307ae002c0e38191076e0f147e882351fdd008e00d80050996002c70785f10f821f344cd8a4900fe1a242a8854b0aa621c44658eef1dfe3b542c485bb028635f200dc01b000a17c43e189cd0135006e82e8004801b03947e281c0800b00141508005001617c43e18a0b13d21f3434487c114921f244ec8023001a004400d802510e2221c47188e5119643240d480a51daa25b40a18d7d0ba205d436d815f1c750096006801b0be21f0c50589e9004600442aa854b11da127416f88ce8047009c006c00d0be21f0c3e087cb0f9a282c4e6899b17321a244f4800b049e00840a3806103be098412988ec801b0014005800d0046053401285f1001e1f0c3e0886b117a22fc44088b92286085a012c00b000a231c44888eb102223cc43d88d50ea62a8c6f7849d06420c7c040807d0f861f243e086cd141627644a58a4909623bac76a896d01861a4a011c00d000a45dc3e187c90f82282c4a5899b13d2021c150823303ba003c463805b117900362db800522ee1f041eb82ef002a001400591770f86282c4f487cb17321f044cd876300060a841198295053e0c14475849d0aaa00ba002c00500220034007c00304fe17c411987530f860ab4155800f134627343b183e301aa0e1401886030e821b540da830d009100360068005004e007e46082e31179001603780050be61f0c50589e90f962e643e0899b0f92252c4e680d503722734005824f1c1e078c16781ab08d2119c63281470a0e00a2002c00d032e16dc0a685f30f86282c4d189cd13d2045c74780d503ba00141f183e1035601f41c280430ab10036144800b001a15442a9854b10e2201c47183d7119617c43e487c10f9a252c4cd892314921a2400f80111daa06fc44d827b0132135419980390462066435182210285007e2a588e30b6e2b12006c00d0022009c40588ed11ca155424e801b119e0b7c2f8401b8006005e0138310801b0bbc2f987c107ae003400ac8cd00e223ca006c2ef0be61f244a587c114920f5c3e18a0b13d21d8c4e683df032e005446a88eb0aae155424e802312da1e8403581e50ba200343968322802b065c05f88cb08da1a12005c025001603dc00a81ff003e142c04b80c8802b009400580f70006005c085801500a2018c02680ed00ee1f243e08bbd13b2266c5248e3501de006c0798097019208445fa83a51cda20b40158e210ace34c4042916a8037013403b87c114921f244ec8bbd001603b40318051002e042c01280f7016a0ed401f80c900360842026c06300a200540058017004a000c2f987c90f822ef44cd8083012e08442bf804c8107000c00a8017007e16e203bc00b01fd006e2c18b1700361a34736867c80a3152401f8063002a005c00185f300a200ac2dc40638016005c008808701da03fc3e0899b012500fe7d280158016005c085802501ee039c2f987c30f921f043e689a3177a27644cd8a490d120054064807704222fd42bf83a5010603b404986370022018c04780a901f232c4736803f02b60482054c025001603dc00a80c9002e17cc3e686890216039c3e087c30ec61f245de807704222fd41d2899b044e15fc04180ed01260044031808f19ea0a7c18389d9159605641e38d310585023e31b82cb059a20b2031c00b002e00942f987c314161f044cd87cd0d120054064807701ee1f245de8bf5042215fc1d2808301da252c073810b025205dc047817914660b3411880628127042c09780ee8107002c01280f7044e000c041804d809a0404745408f804a002c07b877b17e20e0401f408382160044077823b232e04da03bc00b002a032401280170be61f3434487c91296039c08580f70a9a153c01f82c1047602c4079849d04822cd201fc00b004a03dc1138129000609fc67a8e630e050056012800b002e17cc3e0899b0216000c01f801501da01dc71a80f3015603ba00ac015032e009400580170be61f3434487c912962ef43e180e7021603dc0948003233203e4041808f01e60404512408f941612744a0896517e2066c18f867b0ce21b7417d8e8d02b9020e01f800b002e17cc3e0899b0099005601f80250016005c2f9800300a2005403b80ab01e501de01f800b01da009400b85f30f8229243e4894b01ce042c07b8129093a0dbc0b982311cda1a8c19a40158a92005c2f9803f00a2000c20d801480a31f044cd800b009b042c54980ee807f002c00b85f30f82))) (q (q (ReplayFast.packedGroup 6 0x6e00182a51d4e394a004c0150002035c006801b00121dbc1334009802a000c00080d700f2160411c800916ee003e5fc87d90fc6266c5cc8087001d002600a8001000a000c06b81a102d6160400684a50a921544004818704962b4c0a487ed0ba22f9c596872d05aa0f8200dc0150006000406b80790b0200343b781eb04ce089c00d8c210785006e1958a42801b002c0018001002a076400880d7019612742a58067048e30bc3ef87e10fc629445968bbd17320ed400d8187049600344a08eb9231e01cc05a881e8037002c000810103da076200ac00b000206da009c3e117ce1f7c06a400b8002002c020400f800201e40c3824b009e2d3c09d400b8016110401380010006001403c800f0206032c0a383d7030e092c0a482ef001a0a2c0998771055601542b1400f804e000c00080b300f2002c08782ef08ba003c0e2808d1bf1003e007809d0015003e000800300f2024460382ee8017009c005400d8002092c09a400b800201046c680010016003406b80010196000403c85b70002000c002818708da04cc0c18149001e0b442c69183082a1fc415581270e9d003e001818308da04cc00790010ee61fac8c782b11de5003e00180050aae21142b180550ee1003617780010081002e00083d70081001600081e680070424000c001001e000c07b81ff0a1600740644003804e002c00780fd01de2ab400580050026003c07780fd000213dc04380ed0006042c11d8014800700140068002802b17d404c87c11336248c524811f00420952009c005001e00040dd85a10016391c11f400f800213dc00a800f0bea1f0c4d189cd10c60352007c01b0052003c00980008037006c00a4029802a11040024015801e00040e88027001e000413981d1000a002c72385f500ae1f2c2848b99209226aa007c00f002a00140558002801f0014086800e803b000c0b18004801f00540008005014e003c13e85f50f86268c4e6801d00522fe41f084ab00b900a600280a7002a021c017401d850a23aa007c005002a0004053800b07ae0bbc2fa87c1133629240518505001d005682e8005800a000400a8029003a09b40b6800109ee000c62f8f6720ed00a6002801b800213dc8bf4015800a000427b800b000605bc159808b06ea26fc6c6801c800b00040338027001600542fa87cb140e1a0c3e189cd1346006c0008005018e0b840ce80d503ba3c9c1f082790956156200dc31b0001005600080e709f603ca002c00100ce009c17783d7000a00042fa80d30f8213ec4cd800f80b223aa002c00100de3f1a000c01b000a00040078011002a2ba2012c0270161006e00280010006003c0b480530ace006c710400f805200140348001004a0624014800b0006003c2dc87c510be069c5be40298016009407e8003000a004400083d701da17e43e08a4900520224023802a804b00940018001001600b401a8ef506e900b60128005002200040078ae880570b9c6084025800a009c00183d70022002c08085f10f861f043e587631492281c5cc8023005a1a0c0d480a5062e180c36a802b1cb6001400885f10f861d8c3e08a490f962e6400580a5062e06a450386830c061b5401585630f9a1a240008897004a051c19781d28057002c001827f01e221b2011c2e7087a2e2c71f813117250016000800b000a008c0158015047d00ae01180010056000a011c005004617dc3e0899b01de0004001823b023e15fc0c489a68047001407780010046095c00781da8047001400080230b6e03cc07785f50f82266c13087cb173229243e1800f01f2027c07740238002110400280ef01e6008c07b8031047604b2018c005004609740778001001e17e43e0899b03b6048a011c005000206245dc40218afe13ca006c50d02d206445708573001a13b41598af70531001600080050062008c0104031800217cc00280150006008c015802f80161f2c503868317321f04524899b0f86273467682530352098c0ef814505fd00ae0c88b7c80471434364855d021e06b200ac00300160f5c00781630412217a002c0050042005400285f30f8229244cd80010016000c01580230146078c236803a80472df40e380370302008c7a190b08057021c00285f30f82266c00a845d03c5008e2b3839a802b00140108015000a17cc3e0899b0f8627344fd802310122334476825b04a606a4823814105fd008e0028015001617cc3e58a070d061f044cd87cd0d122e643e189cd00561604011800b18a221b2015c00b004621d200ac001001f002c00183d70012159c7a1885f16fa09646084005801e001400585f30f86268c4e483df0b6e21ec300800b10f617cc3e686890f86268c00084a52082051c144838500c21562007c005001e17cc3e189a3139216dc3e0899b139a06ac0a68e8f17f200544c1829d07c20774130867d070a158a012c00b027a0b3404a8303053e01ec1ba402384c2051c03081de8037022c83b40058002003c00286c9118e22e408783010171003e000855d0006002604380c5137a00247a340059b1a0006005800501fa003c07c85f10f962e643e08a490036004400180170002338c076401b800a03bc00780f9001603f42fa87c11336008c07b825300061f3434487cb17321f245de87c31346039c1218263036619f4012802b0476006c064806d1a0d00ae390811e804b03dc094825d1a2e) (ReplayFast.packedGroup 4 0x26003800b001a02ac00180010012024406a87df0dfa001c000800d0b4e3bdc0e2851f04010036003800d02c6001c0008003002a003404882a5007a071403c8009032e03446ef87091b061f7c3ec85890b0e047437e899b00961b8400c400d8006000403c800d0012005c0098fd70389004e003800300020024807818b00260b0462e8165030d005e0008091001a032c03c8009002e07141248003002a00146ef870901b2036c0e78290802f029c0034013800e16d4807400d800201e4006801f000d00360018001010e0024048824b1b05002600a8003000e00042a4854b095e032a003c00b0002000c0038009001a16e4107400d80060004003800d02d614ac4f189050a920c64009400d8016000c0008009001a083c2dc8006801b1034003c00b000a000400180150012071406b80cb03b2019c2a5849d002200340b582c5034a0354118831f06421f7c3f087d9000e2cb45de81f90e461d044a0824506da000c16e919c801b0f7c006800b0002000c00a800503b2004406b80cb093a152c0338009038a092c15c82c5034a214c1868231035d0036000800b03b2005c0008003002a032c00480d701220924187400980160034004810103da01a2006c01500020024006876f00660cac0f58103044e290c00580010202051c00d80230121)) (q (ReplayFast.packedGroup 3 0x38847a180e31b69000e00381190015000600a80070002000c00481eb044e0014005808716fa071c0c8818f2162086467c4005800e002c0a58015000600140008091001207ac03c800d038a092416b840f0e361c6438b86fd139a266c0be81950aed003600381070017001c006800f002641942d98003002a001c000800b0196003400481eb00260b040078297053e0bac2d3801102aa150414d82a901d1004e005800701620032007c00d00160c54003400d801e000400a8003001a032c2a590010fd600040328078801f000c000801505de01e4065854b001d003600a80030002024403c80cb001207ac16482a5052d) (ReplayFast.packedGroup 1 0x3800b000a00042d3802505d20bac7f440018012000c0008ae88013001c220800a8007001400580030ace)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h58 h59 h64 h81 h89 h90 h100 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u81 Z2532 81) 117) 121)
  have u105 := (R (R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123) u125 125)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2471393 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3917,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1129 7),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3098⟩,⟨⟨Z434,Z4037,Z434,Z434⟩,Z1431,Z2424,Z3331⟩,⟨(R u70 Z668 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2654,Z3578⟩,⟨(R u81 Z925 81),(R u6 Z1918 6),Z2811,Z3775⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3959,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1172 32),(R u100 Z2264 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z495,Z4074,Z495,Z495⟩,(R u32 Z1483 32),(R u57 Z2502 57),Z3384⟩,⟨(R u7 Z704 7),Z1710,Z2684,Z3619⟩,⟨(R Z976 u28 28),(R u7 Z1965 7),Z2839,Z3824⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3993,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u105 Z2313 105),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z557,Z4119,Z557,Z557⟩,Z1534,(R (R Z2588 u113 113) u122 122),Z3430⟩,⟨(R u48 (R u32 Z749 32) 48),Z1789,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3670⟩,⟨(R u81 Z1041 81),(R u71 Z2002 71),Z2875,Z3858⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4013,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1371 u89 89) u123 123),(R u48 Z2387 48),Z3295⟩,⟨⟨Z610,Z4139,Z610,Z610⟩,Z1560,(R Z2619 u59 59),Z3505⟩,⟨(R u90 (R u81 Z873 81) 90),(R u100 Z1848 100),(R u117 Z2782 117),Z3724⟩,⟨(R u70 Z1086 70),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2909,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3927,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1142 71),(R u105 Z2198 105),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u90 Z463 90),Z4042,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1450,(R Z2430 u112 112),Z3339⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2662,Z3596⟩,⟨Z931,(R u70 Z1938 70),Z2815,Z3782⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3971,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1186,Z2276,Z3199⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,Z1491,Z2551,Z3390⟩,⟨(R u71 Z720 71),(R u100 Z1731 100),Z2688,Z3632⟩,⟨Z988,(R u7 Z1973 7),(R u117 Z2844 117),Z3828⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3997,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1333,Z2363,(R Z3237 u59 59)⟩,⟨⟨Z576,Z4123,Z576,Z576⟩,(R u32 Z1538 32),(R Z2593 u122 122),Z3436⟩,⟨Z766,(R u100 Z1830 100),Z2753,Z3696⟩,⟨Z1057,Z2011,(R Z2884 u64 64),Z3862⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4018,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1403 90),(R u48 Z2392 48),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4151,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1575,Z2630,Z3512⟩,⟨(R u90 (R u81 Z880 81) 90),Z1852,(R u117 Z2786 117),Z3738⟩,⟨(R u70 Z1095 70),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u57 Z2925 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1150 71),Z2214,(R u57 Z3111 57)⟩,⟨⟨Z477,Z4047,Z477,Z477⟩,Z1454,(R u48 Z2444 48),Z3353⟩,⟨(R u7 Z688 7),(R u1 Z1653 1),(R u100 Z2676 100),Z3610⟩,⟨(R u81 Z939 81),(R u70 Z1946 70),(R Z2830 u53 53),Z3787⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3979,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1232 57),(R Z2300 u46 46),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4086,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R u90 Z1512 90),(R Z2563 u58 58),Z3413⟩,⟨(R u71 Z727 71),Z1746,(R u100 Z2692 100),Z3641⟩,⟨Z1003,(R u7 Z1978 7),Z2849,Z3832⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4003,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1345 u28 28) u59 59),(R Z2377 u112 112),Z3257⟩,⟨⟨Z580,Z4129,Z580,Z580⟩,(R u32 Z1543 32),Z2606,Z3443⟩,⟨(R u81 (R u65 Z821 65) 81),(R u100 Z1836 100),Z2767,Z3712⟩,⟨(R u6 Z1067 6),(R u100 Z2043 100),Z2890,Z3867⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4025,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1410,Z2396,Z3319⟩,⟨⟨(R u6 Z635 6),Z4156,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1581 u96 96),(R (R Z2644 u113 113) u123 123),Z3528⟩,⟨Z898,(R u117 Z1881 117),Z2791,Z3758⟩,⟨(R u70 Z1102 70),(R u105 Z2150 105),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u71 Z1156 71),(R u100 Z2257 100),(R u57 Z3124 57)⟩,⟨⟨Z484,Z4068,Z484,Z484⟩,(R (R Z1477 u89 89) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3376⟩,⟨(R u7 Z697 7),Z1693,Z2680,Z3615⟩,⟨Z952,(R u70 Z1951 70),(R u117 Z2835 117),Z3816⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3985,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u90 Z1309 90),Z2304,Z3226⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4113,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1517,Z2579,Z3422⟩,⟨Z735,(R Z1769 u36 36),(R u117 Z2730 117),Z3651⟩,⟨(R u117 Z1034 117),(R u71 Z1994 71),Z2862,Z3839⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4009,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1353,(R u48 Z2383 48),(R Z3262 u123 123)⟩,⟨⟨Z596,Z4134,Z596,Z596⟩,Z1549,(R Z2615 u59 59),Z3489⟩,⟨Z845,(R u100 Z1841 100),(R Z2776 u53 53),Z3718⟩,⟨(R u6 Z1074 6),(R u121 (R u105 Z2096 105) 121),Z2902,Z3873⟩⟩,⟨⟨⟨(R Z391 u41 41),Z4030,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u90 Z1417 90),Z2419,Z3324⟩,⟨⟨(R u6 Z647 6),Z4164,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1585 u96 96),Z2648,Z3572⟩,⟨Z916,Z1905,Z2796,Z3762⟩,⟨(R u7 Z1116 7),(R Z2169 u122 122),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3919,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u7 Z1130 7),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z442 u26 26),Z4038,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1434,Z2425,Z3333⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2656,Z3579⟩,⟨(R u81 Z926 81),(R u6 Z1921 6),Z2812,Z3776⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3961,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u32 Z1174 32),Z2265,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z496,Z4075,Z496,Z496⟩,(R u32 Z1484 32),(R (R Z2511 u17 17) u53 53),Z3385⟩,⟨(R u7 Z706 7),(R Z1715 u36 36),(R u100 Z2685 100),Z3620⟩,⟨(R Z977 u28 28),(R u7 Z1967 7),Z2840,Z3825⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3994,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u105 Z2320 105),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z568,Z4120,Z568,Z568⟩,(R u32 Z1535 32),(R (R Z2589 u113 113) u122 122),Z3432⟩,⟨(R u32 Z751 32),(R (R Z1798 u67 67) u97 97),(R (R u117 Z2750 117) u125 125),Z3689⟩,⟨(R u117 (R u81 Z1043 81) 117),(R u71 Z2003 71),(R Z2880 u64 64),Z3859⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4014,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1372 u89 89) u123 123),(R u48 Z2388 48),Z3301⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,Z1571,(R Z2620 u59 59),Z3508⟩,⟨(R u81 Z875 81),(R u100 Z1849 100),(R u117 Z2783 117),Z3733⟩,⟨(R u70 Z1089 70),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2910,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3931,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),(R u105 Z2200 105),(R Z3103 u123 123)⟩,⟨⟨(R u90 Z466 90),Z4044,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1451,(R Z2431 u112 112),Z3341⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),Z2665,Z3598⟩,⟨Z933,(R u70 Z1940 70),Z2823,Z3783⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3973,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1210 u96 96),(R (R Z2297 u41 41) u46 46),Z3200⟩,⟨⟨Z519,Z4081,Z519,Z519⟩,(R u32 Z1496 32),Z2553,Z3401⟩,⟨(R u71 Z721 71),(R u100 Z1733 100),(R u100 Z2689 100),Z3633⟩,⟨Z998,(R u7 Z1974 7),(R u117 Z2845 117),Z3829⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3998,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1334,Z2365,Z3245⟩,⟨⟨Z577,Z4125,Z577,Z577⟩,(R u32 Z1539 32),Z2594,Z3437⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1833 100),Z2764,Z3707⟩,⟨(R u6 Z1060 6),(R u48 Z2019 48),(R Z2885 u64 64),Z3863⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4021,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1404 90),Z2393,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4152,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1576,(R (R Z2641 u113 113) u123 123),Z3515⟩,⟨(R u90 Z882 90),Z1854,(R u117 Z2787 117),Z3739⟩,⟨(R u70 Z1097 70),(R u105 Z2145 105),(R u57 Z2927 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1152 71),(R Z2221 u123 123),(R u57 Z3112 57)⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,Z1456,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3372⟩,⟨(R u7 Z691 7),(R u1 Z1656 1),Z2677,Z3611⟩,⟨Z942,(R u70 Z1947 70),(R Z2832 u53 53),Z3789⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3980,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1235 57),(R (R Z2301 u41 41) u46 46),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4087,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u90 Z1513 90),(R Z2565 u58 58),Z3415⟩,⟨(R u71 Z729 71),Z1760,(R u100 Z2693 100),Z3642⟩,⟨Z1004,(R u71 Z1988 71),Z2850,Z3833⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4004,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1346 u28 28) u59 59),(R Z2379 u112 112),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z586,Z4130,Z586,Z586⟩,(R u32 Z1544 32),Z2607,Z3445⟩,⟨(R u81 (R u65 Z824 65) 81),(R u100 Z1837 100),Z2768,Z3713⟩,⟨(R u6 Z1069 6),(R u100 Z2049 100),Z2896,Z3868⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4026,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1411,Z2398,Z3320⟩,⟨⟨(R u6 Z638 6),Z4157,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1582 u96 96),(R Z2645 u123 123),Z3540⟩,⟨Z903,(R u117 Z1886 117),Z2792,Z3759⟩,⟨(R u70 Z1103 70),(R u105 Z2152 105),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z3949,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1163,(R u100 Z2258 100),(R Z3129 u53 53)⟩,⟨⟨Z486,Z4070,Z486,Z486⟩,(R (R Z1479 u89 89) u125 125),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3378⟩,⟨(R u7 Z700 7),Z1698,(R u100 Z2681 100),Z3616⟩,⟨Z954,Z1952,(R u117 Z2836 117),Z3817⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3986,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u90 Z1312 90),(R u105 Z2307 105),Z3227⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4114,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u90 Z1525 90),Z2580,Z3424⟩,⟨Z739,(R u100 Z1777 100),(R u117 Z2736 117),Z3661⟩,⟨(R u81 Z1035 81),(R u71 Z1997 71),Z2863,Z3840⟩⟩,⟨⟨⟨Z315,Z4010,Z315,Z315⟩,Z1354,(R u48 Z2384 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z599,Z4136,Z599,Z599⟩,Z1550,(R Z2616 u59 59),Z3491⟩,⟨Z858,(R u100 Z1844 100),(R Z2777 u53 53),Z3719⟩,⟨(R u6 Z1076 6),(R u121 (R u105 Z2102 105) 121),Z2906,Z3874⟩⟩,⟨⟨⟨Z421,Z4031,Z421,Z421⟩,Z1421,Z2420,Z3325⟩,⟨⟨(R u6 Z650 6),Z4165,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1589 32),Z2649,Z3574⟩,⟨(R Z919 u17 17),(R u6 Z1909 6),Z2797,Z3763⟩,⟨(R u7 Z1118 7),Z2170,Z3095,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3921,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1132,(R (R Z2195 u44 44) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u90 Z459 90),Z4039,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1437,Z2427,Z3335⟩,⟨(R u70 Z673 70),(R (R u32 Z1611 32) u64 64),Z2658,Z3591⟩,⟨(R u81 Z928 81),(R u6 Z1924 6),Z2813,Z3778⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3965,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1178 32),(R u100 Z2269 100),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z506,Z4076,Z506,Z506⟩,(R u32 Z1485 32),Z2541,Z3386⟩,⟨(R u71 Z714 71),(R Z1716 u36 36),Z2686,Z3623⟩,⟨Z979,(R u7 Z1968 7),Z2841,Z3826⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3995,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u90 Z1321 90) u122 122),(R Z2326 u125 125),(R Z3235 u64 64)⟩,⟨⟨Z574,Z4121,Z574,Z574⟩,(R u32 Z1536 32),(R (R Z2591 u113 113) u122 122),Z3433⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1827 100),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3690⟩,⟨(R u117 Z1045 117),(R u71 Z2004 71),(R Z2881 u64 64),Z3860⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4015,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1373 u123 123),(R u48 Z2389 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,Z1572,Z2626,Z3509⟩,⟨(R u90 (R u81 Z876 81) 90),(R u100 Z1850 100),(R u117 Z2784 117),Z3735⟩,⟨(R u70 Z1091 70),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2911,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3933,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),(R u105 Z2207 105),(R Z3104 u122 122)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4045,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1452,(R Z2432 u112 112),Z3351⟩,⟨Z682,(R u1 Z1647 1),Z2674,Z3599⟩,⟨(R u81 Z935 81),(R u70 Z1941 70),Z2824,Z3784⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3975,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1213 u96 96),(R (R Z2298 u41 41) u46 46),Z3204⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4083,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R u32 Z1497 32),Z2560,Z3410⟩,⟨(R u71 Z723 71),Z1736,(R u100 Z2690 100),Z3635⟩,⟨Z1001,(R u7 Z1976 7),(R u117 Z2846 117),Z3830⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4001,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1336,Z2372,Z3246⟩,⟨⟨Z578,Z4126,Z578,Z578⟩,(R u32 Z1540 32),Z2595,Z3439⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1834 100),Z2765,Z3708⟩,⟨(R u6 Z1063 6),(R u48 Z2025 48),Z2886,Z3864⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1405 90),Z2394,Z3317⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4154,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1578,(R (R Z2642 u113 113) u123 123),Z3522⟩,⟨(R u90 Z886 90),(R (R Z1875 u5 5) u53 53),(R u117 Z2788 117),Z3741⟩,⟨(R u70 Z1099 70),(R u105 Z2147 105),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3940,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),(R u100 Z2251 100),(R u57 Z3117 57)⟩,⟨⟨Z480,Z4066,Z480,Z480⟩,Z1468,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3373⟩,⟨(R u7 Z694 7),(R u1 Z1659 1),Z2678,Z3613⟩,⟨(R Z949 u67 67),(R u70 Z1949 70),(R u117 Z2833 117),Z3791⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3981,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u90 Z1306 90),(R Z2302 u41 41),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z527,Z4088,Z527,Z527⟩,(R u90 Z1514 90),(R Z2566 u58 58),Z3417⟩,⟨(R u71 Z730 71),Z1763,Z2695,Z3644⟩,⟨Z1006,(R u71 Z1991 71),Z2857,Z3835⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4007,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1347 u28 28) u59 59),(R Z2381 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z590,Z4131,Z590,Z590⟩,Z1545,Z2610,Z3446⟩,⟨(R u81 (R u65 Z830 65) 81),(R u100 Z1839 100),Z2770,Z3715⟩,⟨(R u6 Z1071 6),(R Z2061 u112 112),Z2897,Z3870⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4028,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u90 Z1415 90),Z2399,Z3321⟩,⟨⟨(R u6 Z641 6),Z4162,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1583 u96 96),(R (R Z2646 u113 113) u123 123),Z3545⟩,⟨Z905,(R u117 Z1892 117),Z2793,Z3760⟩,⟨Z1110,Z2154,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3895⟩⟩⟩,⟨⟨⟨⟨(R Z164 u36 36),Z3951,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u32 Z1165 32),Z2259,Z3158⟩,⟨⟨Z490,Z4071,Z490,Z490⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2490 57),Z3380⟩,⟨(R u7 Z701 7),Z1699,Z2682,Z3617⟩,⟨(R Z973 u28 28),Z1958,Z2837,Z3818⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3987,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u105 Z2309 105),Z3231⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4116,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u90 Z1526 90),Z2583,Z3425⟩,⟨(R u32 Z745 32),(R u100 Z1778 100),(R u117 Z2742 117),Z3663⟩,⟨(R u117 (R u81 Z1037 81) 117),(R u71 Z1999 71),Z2869,Z3841⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4011,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1356,(R u48 Z2385 48),Z3291⟩,⟨⟨(R Z601 u5 5),Z4137,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1552,Z2617,Z3495⟩,⟨(R (R Z866 u17 17) u26 26),(R u100 Z1846 100),(R u117 Z2780 117),Z3721⟩,⟨(R u6 Z1077 6),(R u105 (R (R Z2112 u73 73) u97 97) 105),Z2907,Z3875⟩⟩,⟨⟨⟨Z425,Z4033,Z425,Z425⟩,(R Z1426 u96 96),Z2421,Z3327⟩,⟨⟨(R u70 Z664 70),Z4166,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1590 32),Z2651,Z3575⟩,⟨(R Z921 u17 17),(R u6 Z1912 6),Z2805,Z3764⟩,⟨(R u7 Z1120 7),Z2188,Z3096,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3925,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u71 Z1139 71),(R (R Z2196 u41 41) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z460,Z4041,Z460,Z460⟩,Z1449,(R Z2429 u112 112),Z3337⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2660,Z3593⟩,⟨Z929,(R u70 Z1935 70),Z2814,Z3780⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3967,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1181 32),(R Z2272 u112 112),Z3198⟩,⟨⟨Z507,Z4079,Z507,Z507⟩,Z1490,Z2547,Z3388⟩,⟨(R u71 Z717 71),(R u100 Z1730 100),(R u100 Z2687 100),Z3629⟩,⟨Z986,(R u7 Z1971 7),(R u117 Z2843 117),Z3827⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3996,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1322,Z2361,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z575,Z4122,Z575,Z575⟩,(R u32 Z1537 32),(R (R Z2592 u113 113) u122 122),Z3434⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1828 100),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3692⟩,⟨(R u117 (R u81 Z1048 81) 117),Z2005,(R Z2883 u64 64),Z3861⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4017,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1374 u89 89) u123 123),(R u48 Z2390 48),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4150,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1573,Z2627,Z3510⟩,⟨(R u81 Z878 81),(R u100 Z1851 100),(R u117 Z2785 117),Z3737⟩,⟨(R u70 Z1093 70),(R (R (R Z2142 u41 41) u46 46) u58 58),(R u57 Z2923 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3935,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R u105 Z2211 105),(R u57 Z3106 57)⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,Z1453,(R Z2433 u112 112),Z3352⟩,⟨Z686,(R u1 Z1650 1),Z2675,Z3602⟩,⟨(R u81 Z937 81),(R u70 Z1944 70),(R Z2829 u53 53),Z3786⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3977,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1229 57),(R (R Z2299 u41 41) u46 46),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4084,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1506 u26 26),(R Z2562 u58 58),Z3412⟩,⟨(R u71 Z726 71),(R (R Z1744 u66 66) u97 97),Z2691,Z3639⟩,⟨Z1002,(R u7 Z1977 7),(R u117 Z2847 117),Z3831⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4002,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1344 u28 28) u59 59),Z2374,Z3247⟩,⟨⟨Z579,Z4128,Z579,Z579⟩,(R u32 Z1541 32),Z2600,Z3441⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1835 100),Z2766,Z3710⟩,⟨(R u6 Z1065 6),(R Z2034 u36 36),Z2887,Z3866⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1409,Z2395,Z3318⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,Z1579,(R Z2643 u113 113),Z3524⟩,⟨(R u90 Z889 90),(R (R Z1876 u5 5) u53 53),Z2790,Z3756⟩,⟨(R u70 Z1100 70),(R u105 Z2148 105),Z3052,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3943,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),Z2252,(R u57 Z3118 57)⟩,⟨⟨Z481,Z4067,Z481,Z481⟩,(R (R Z1476 u89 89) u125 125),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3375⟩,⟨(R u7 Z695 7),(R Z1661 u41 41),(R u100 Z2679 100),Z3614⟩,⟨Z951,(R u70 Z1950 70),(R u117 Z2834 117),Z3792⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3982,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u90 Z1307 90),(R u105 Z2303 105),Z3211⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,Z1516,(R Z2567 u58 58),Z3420⟩,⟨(R u71 Z732 71),(R Z1768 u36 36),(R u117 Z2729 117),Z3645⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u71 Z1993 71),Z2859,Z3837⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4008,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1348 u59 59),Z2382,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z593,Z4133,Z593,Z593⟩,Z1547,Z2613,Z3488⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),(R u100 Z1840 100),Z2771,Z3716⟩,⟨(R u6 Z1073 6),(R u121 (R u105 Z2093 105) 121),Z2899,Z3871⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4029,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u90 Z1416 90),Z2401,Z3323⟩,⟨⟨(R u6 Z644 6),Z4163,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1584 u96 96),Z2647,Z3550⟩,⟨Z907,(R (R Z1900 u69 69) u97 97),Z2794,Z3761⟩,⟨(R u7 Z1113 7),Z2161,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3957,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u32 Z1168 32),(R u100 Z2263 100),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z493,Z4073,Z493,Z493⟩,Z1481,(R u57 Z2496 57),Z3382⟩,⟨(R u7 Z703 7),Z1701,(R u100 Z2683 100),Z3618⟩,⟨(R Z975 u28 28),(R u7 Z1962 7),Z2838,Z3823⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3988,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2311,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4117,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1531 u96 96),Z2586,Z3427⟩,⟨(R u48 Z746 48),(R u100 Z1780 100),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3665⟩,⟨(R u117 Z1039 117),(R u71 Z2000 71),Z2871,Z3854⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4012,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1370 u89 89) u123 123),(R u48 Z2386 48),Z3292⟩,⟨⟨(R Z602 u5 5),Z4138,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1553,(R Z2618 u59 59),Z3501⟩,⟨(R (R Z870 u17 17) u26 26),(R u100 Z1847 100),(R u117 Z2781 117),Z3722⟩,⟨Z1079,Z2117,Z2908,Z3876⟩⟩,⟨⟨⟨Z428,Z4034,Z428,Z428⟩,Z1428,Z2422,Z3328⟩,⟨⟨(R u70 Z667 70),Z4167,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1601 32),Z2652,Z3577⟩,⟨(R Z924 u17 17),(R u6 Z1915 6),Z2806,Z3773⟩,⟨(R u7 Z1127 7),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3097,Z3911⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471393 ok2471393)
