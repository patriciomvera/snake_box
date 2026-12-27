import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507057660081) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 1744981)) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 101716168335497) (lf 14228185172) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744825) (lf 6241869909)) (node (node (lf 5838675991) (lf 3195179) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3342673) (lf 6241361947) (lf 6241361947)) (node (lf 4228325399) (lf 131955757547606) (lf 4228325399) (lf 4228325399)) (lf 5436448837) (lf 13429788191944442740780))) (node (node (node (lf 73733) (lf 2040023) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 1187973) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 990910679573102740)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 1342104577880981547) (lf 16912539772) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 31338296188951) (lf 3522869) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 125356405981236) (lf 62126769446953) (lf 62126769446953)) (lf 8486466157489772093574) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3440987) (lf 14832607389) (lf 14832607389)) (node (lf 35737953542169) (lf 16644882534) (lf 35737953542169) (lf 35737953542169)) (lf 15906611405) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 208915598770268) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 14362386518) (lf 3154452519) (lf 3154452519)) (lf 35738356244511) (lf 999917878962077846)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 14362484822) (lf 7315234859) (lf 7315234859)) (lf 55530505150531) (lf 122610177982622)) (node (node (lf 119309428007061) (lf 3375425) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 138550948364346) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 136904835899593)) (node (node (lf 12819095703) (lf 3539301) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 16040714443) (lf 132507192090831))) (node (node (node (lf 630829) (lf 25636487230) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 1187847) (lf 1384489) (lf 1384489)) (lf 105565935485086) (lf 51133398278219)) (node (node (lf 99516339626131) (lf 3424547) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3375433) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 15705112648) (lf 33538930286613) (lf 33538930286613)) (lf 120410282221763) (lf 131407411765419)) (node (node (lf 725166411895472272) (lf 3457393) (lf 725166411895472272) (lf 725166411895472272)) (lf 104466222637210) (lf 132505178595529) (lf 1657386792662171728)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419117745) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3539325) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 51132995510293)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 101716168319113) (lf 14630838362) (lf 101716168319113) (lf 101716168319113)) (lf 106115557171377) (lf 51133398294605)) (node (node (lf 84023517438318590189256710) (lf 3457327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 125355600674856) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 61029808365607)) (node (node (lf 4093878293) (lf 3424597) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820822) (lf 126458467762266) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7315497029) (lf 132507057873069))) (node (node (node (lf 1122437) (lf 17249018073) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 11275378728) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 990910679573102740)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 11275477032) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 10330428896601853558792) (lf 3473719) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91882494649641645356941328) (lf 16644472884) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 40136939708425) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3375457) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 16913350780) (lf 106115288703145) (lf 106115288703145)) (lf 5436465223) (lf 9298240007368015970476))) (node (node (node (lf 79791760533807327459983364) (lf 1711436585126035516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 15301910628) (lf 56628003266595) (lf 56628003266595)) (lf 532543) (lf 136903762043081)) (node (node (lf 46730922074131) (lf 3490073) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 15302008932) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 23623073872)) (node (node (lf 7969822186296669536392) (lf 3522881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 119859653066816) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 136905372803241)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 8781650092566125297862) (lf 131407411994831))) (node (node (node (lf 1679505) (lf 141304224686273) (lf 1679505) (lf 1679505)) (node (lf 31339370061861) (lf 10201653272) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260897) (lf 1558296054712582170)) (node (node (lf 117108525703317) (lf 3227941) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 116558433779736) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 1603340847750594596)) (node (node (lf 102815008776339) (lf 3490121) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 117661971955796) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 1080978823360086160) (lf 1657386792527724592)))) (node (node (node (node (lf 1204359) (lf 9445818464107209818288) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 1531270608053633044)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 15436144742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 68725718605853)) (node (node (lf 118208171532435) (lf 3244337) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 16644374568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 1612345298024710182)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (lf 13758980293) (lf 139104127639757))) (node (node (node (lf 1105927) (lf 16711884985) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 12483338298) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401697964) (lf 188022327492630)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 12483436602) (lf 129205167055019) (lf 129205167055019)) (lf 97322144410151951708749891) (lf 1135028616763703500)) (node (node (lf 84122774184073) (lf 3359035) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 116560715481146) (lf 132503030849705) (lf 132503030849705)) (lf 1477224663142137864) (lf 132506789404873)) (node (node (lf 4228112407) (lf 3490145) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 7449731143) (lf 7584211047))) (node (node (node (lf 7379382255801213173892) (lf 140754468831452) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 1917061) (lf 96218610196643) (lf 96218610196643)) (lf 4228341807) (lf 119311307448473)) (node (node (lf 46731190542357) (lf 3244315) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 1917073) (lf 11611234469) (lf 11611234469)) (lf 97926681115943859833552900) (lf 193520221159456)) (node (node (lf 50031738724379) (lf 3195205) (lf 50031738724379) (lf 50031738724379)) (node (lf 417811) (lf 131954281152576) (lf 417811) (lf 417811)) (lf 8560262142083443753096) (lf 9150666052579048063144)) (node (node (lf 35736342732825) (lf 3309933) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051482) (lf 7583965263) (lf 1080995317913600174))) (node (node (node (lf 1679517) (lf 141304157569216) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 12080701492) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208975238779568176) (lf 121510733373595)) (node (node (lf 7822122132367603810436) (lf 3227943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3244363) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973625493) (lf 15705210964) (lf 101716973625493) (lf 101716973625493)) (lf 1053955576194228418) (lf 62129722662989)) (node (node (lf 2886000675) (lf 3506547) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 5704933443) (lf 141303419363561)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1105925) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665309) (lf 121510599237781)) (node (node (lf 1187857) (lf 3227913) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 16107233392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 8389369933)) (node (node (lf 1253401) (lf 3391797) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 109963242962996) (lf 62126769446959) (lf 62126769446959)) (lf 127008023044291) (lf 15638257863)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (node (lf 4362543145) (lf 16644866148) (lf 4362543145) (lf 4362543145)) (lf 14832771277) (lf 132507057823917))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 13422862408) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 14967054551)) (node (node (lf 5570256915) (lf 3195157) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 13422960712) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 111063963566275) (lf 1135028616360984732)) (node (node (lf 101715631349909) (lf 3178813) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607917) (lf 126456320278586) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035271) (lf 128108608430249)) (node (node (lf 14966595743) (lf 3391845) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 14966989007) (lf 7449927759))) (node (node (node (lf 630801) (lf 3129454) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 2031749) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405487) (lf 977398781112287384)) (node (node (lf 83418980732527781374738436) (lf 3277089) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 2031761) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 3162439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 117661166649416) (lf 33538661834789) (lf 33538661834789)) (lf 1486237360290627659) (lf 9150666052578913616040)) (node (node (lf 87045020344130017658339344) (lf 3309935) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559963) (lf 7583965257) (lf 62129856946257))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 12886007872) (lf 97318121824421) (lf 97318121824421)) (lf 11806208974138999439392) (lf 999920078253801626)) (node (node (lf 1677910035) (lf 3424553) (lf 1677910035) (lf 1677910035)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 129757943210180)) (node (node (lf 1286173) (lf 3490127) (lf 1286173) (lf 1286173)) (node (lf 101167217803412) (lf 119861129461846) (lf 101167217803412) (lf 101167217803412)) (lf 5436448843) (lf 68726792429645)) (node (node (lf 6644129827) (lf 3187075) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 5839151123) (lf 141303419347177))))) (node (node (node (node (node (lf 286739) (lf 141303419314385) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 3441021) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311917) (lf 51132995625029)) (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 14362001415) (lf 101716705222821) (lf 101716705222821)) (lf 106115691323553) (lf 6241869901)) (node (node (lf 47830836371475) (lf 3244331) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040468655) (lf 116559507521576) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3277139) (lf 2214830101) (lf 2214830101)) (node (lf 3825524759) (lf 16644751446) (lf 3825524759) (lf 3825524759)) (lf 6241787981) (lf 132507057873125))) (node (node (node (lf 172037) (lf 1892567) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 10200743941) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 120960776315028)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 10200743953) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 121510733455565)) (node (node (lf 18143619751945) (lf 3359031) (lf 18143619751945) (lf 18143619751945)) (node (lf 91880723694654925561987088) (lf 126455917625396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489704943750) (lf 15503777959)) (node (node (lf 8117414157133615939732) (lf 3490139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 138553901154406) (lf 31339638497305) (lf 31339638497305)) (lf 8707854109071898132676) (lf 9298240007368016167116))) (node (node (node (lf 1122313) (lf 208915598770236) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 14630469637) (lf 56628003282983) (lf 56628003282983)) (lf 4362592315) (lf 119311441764553)) (node (node (lf 84672462880915) (lf 3277079) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 122610177917086)) (node (node (lf 6789122479188201341064) (lf 3408193) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 109964048269376) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3359079) (lf 14966579351) (lf 14966579351)) (lf 1116998273120665752) (lf 14966972615) (lf 132507192090799))) (node (node (node (lf 9887797121271134814212) (lf 25636487230) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 1105937) (lf 26940786663461) (lf 26940786663461)) (lf 105015844126878) (lf 51133398278171)) (node (node (lf 117108525670547) (lf 3457315) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 59930162520101)) (node (node (lf 102814874558611) (lf 3408201) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638464533) (lf 131954818023496) (lf 31339638464533) (lf 31339638464533)) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 864779649745649808) (lf 3482023) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844155546) (lf 132505178579145) (lf 1657386792662171696)))) (node (node (node (node (lf 1204357) (lf 9445818464107210014928) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3359103) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 1531274456545771588)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 101716705222793) (lf 15301640199) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728441) (lf 68725718605909)) (node (node (lf 87421443301523) (lf 3522863) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 126455112319016) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 56631493189671)) (node (node (lf 6241361941) (lf 3473749) (lf 6241361941) (lf 6241361941)) (node (lf 1396146674166186006) (lf 15705260122) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7315628109) (lf 139104127639781))) (node (node (node (lf 1220741) (lf 17249018041) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 12080021509) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 1761367)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 12080021521) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 10330428900450345598984) (lf 3506487) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (lf 1477224663142154308) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3408225) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 16644964464) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 9298226494919463764140))) (node (node (node (lf 79791760605864921497911300) (lf 141304224653533) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912532515) (lf 15435874309) (lf 6912532515) (lf 6912532515)) (lf 4362592303) (lf 119311441666201)) (node (node (lf 29139004465171) (lf 3522841) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315234853) (lf 15435874321) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 23623073824)) (node (node (lf 7969822190145161576584) (lf 3547567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 35736342749209) (lf 3506535) (lf 35736342749209) (lf 35736342749209)) (lf 34638576115739) (lf 1712209) (lf 131407411994799))) (node (node (node (lf 1286277) (lf 141303956250817) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 11274616839) (lf 26940786647049) (lf 26940786647049)) (lf 35738356162593) (lf 1558295504352788506)) (node (node (lf 117110136316053) (lf 3309861) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 117657945423896) (lf 4228259887) (lf 4228259887)) (lf 8412670170696942895236) (lf 1603336999258325028)) (node (node (lf 120407194820755) (lf 3539273) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 119860995244116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 1080978823225868432) (lf 132507192107241)))) (node (node (node (node (lf 1335431) (lf 9445818464106941382832) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 12544200348022960848916)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 1916935) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197630113) (lf 6241820749)) (node (node (lf 711652314142883974) (lf 3260721) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (lf 127008023060679) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (node (lf 4362543157) (lf 126459138850916) (lf 4362543157) (lf 4362543157)) (lf 14832738507) (lf 139104127639725))) (node (node (node (lf 73735) (lf 141303956185305) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 12885426181) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697948) (lf 1540278906820018198)) (node (node (lf 5570207763) (lf 3391763) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 12885426193) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 995415378645057692)) (node (node (lf 119307280507029) (lf 3391803) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607919) (lf 117660227125306) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 12322920481182758551622) (lf 62129856897071))) (node (node (node (lf 7379454313395251101828) (lf 140754468831420) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 16107044869) (lf 127004935774371) (lf 127004935774371)) (lf 4228341791) (lf 136903762026649)) (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 16107044881) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 6913040483)) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 16644571200) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 8855486620552901755048)) (node (node (lf 2214830105) (lf 3342701) (lf 2214830105) (lf 2214830105)) (lf 11584825526706189451290) (lf 5436448841) (lf 1080995317645164718))) (node (node (node (lf 1679533) (lf 141303889133760) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 12482723847) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208975238779568160) (lf 122610245001371)) (node (node (lf 7822230220957683957892) (lf 3309863) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 15704719384) (lf 7449468971) (lf 7449468971)) (lf 47833655337027) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3260747) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398221003) (lf 62129722662957)) (node (node (lf 3422871587) (lf 3539315) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 5704933395) (lf 132507192074449)))) (node (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 1089543) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 119311307415701)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 2031623) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 8389369885)) (node (node (lf 18143619768341) (lf 3424565) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 116560312827956) (lf 35737416605737) (lf 35737416605737)) (lf 7896134315035445444742) (lf 15638257831)) (node (node (lf 14832378013) (lf 3539287) (lf 14832378013) (lf 14832378013)) (node (lf 4362543129) (lf 138553766936676) (lf 4362543129) (lf 4362543129)) (lf 15906513101) (lf 139104396091597))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 25841275035683) (lf 14227767301) (lf 25841275035683) (lf 25841275035683)) (lf 1564735) (lf 122609976533143)) (node (node (lf 82814444134824463330082835) (lf 3227925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 122610245099727)) (node (node (lf 119307817394325) (lf 3195197) (lf 119307817394325) (lf 119307817394325)) (node (lf 132504104607913) (lf 15704997946) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013061) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3424613) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 16040730831) (lf 7449927727))) (node (node (node (lf 368645) (lf 25636487230) (lf 368645) (lf 368645)) (node (lf 1035920284480454790) (lf 16912449541) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691405471) (lf 1117012018962432152)) (node (node (lf 86321931657363) (lf 3326241) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 16912449553) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 10404369013426501156891) (lf 3211591) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661834773) (lf 119860189937736) (lf 33538661834773) (lf 33538661834773)) (lf 113813212455107) (lf 131407546245323)) (node (node (lf 106113677910173) (lf 3375473) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 101553901283135817486237712) (lf 62129856946225))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 13422362631) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 120960977551514)) (node (node (lf 47830433718291) (lf 3457321) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 98967321215016) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687899719) (lf 129757943210148)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (node (lf 103366241058964) (lf 125358687682646) (lf 103366241058964) (lf 103366241058964)) (lf 5167996997) (lf 68726792429613)) (node (node (lf 87650737709102135901454371) (lf 3219847) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 6107586627) (lf 132507057856689))))) (node (node (node (node (node (lf 548883) (lf 141303419314353) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3473789) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 51132995624981)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 14362402902) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744817) (lf 8389369947)) (node (node (lf 5838659603) (lf 3260715) (lf 5838659603) (lf 5838659603)) (node (lf 11745452199) (lf 117659019165736) (lf 11745452199) (lf 11745452199)) (lf 98531217785703672605851654) (lf 1892455)) (node (node (lf 4093911069) (lf 3375445) (lf 4093911069) (lf 4093911069)) (node (lf 3422871575) (lf 138552827412566) (lf 3422871575) (lf 3422871575)) (lf 7315529805) (lf 139104396091627))) (node (node (node (lf 303109) (lf 16644882646) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 10201636888) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 118761551593620)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 10201735192) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 139103053766869)) (node (node (lf 31337759285257) (lf 3408183) (lf 31337759285257) (lf 31337759285257)) (node (lf 91882494582086001678942224) (lf 15704948788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3342685) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 16108044400) (lf 35737953443865) (lf 35737953443865)) (lf 1695823) (lf 9298240007368016167084))) (node (node (node (lf 40134926082057) (lf 208915598639164) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912548903) (lf 14630821978) (lf 6912548903) (lf 6912548903)) (lf 4362592303) (lf 136903762043093)) (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 14630920282) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 122609909481630)) (node (node (lf 7969714099905612644488) (lf 3440961) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 434227) (lf 116561118134336) (lf 434227) (lf 434227)) (lf 119311039013001) (lf 128108474212521)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 16040714439) (lf 132507192058063))) (node (node (node (lf 1286289) (lf 141304224751857) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 1187975) (lf 31338833174565) (lf 31338833174565)) (lf 1581121) (lf 1558296054712647754)) (node (node (lf 117110136283283) (lf 3522851) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3424585) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 16644636744) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 864779649745617040) (lf 3506545) (lf 864779649745617040) (lf 864779649745617040)) (lf 103366643761306) (lf 941365585509941392) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014896) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 12544200348022960848916)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 15301927012) (lf 128105521225897) (lf 128105521225897)) (lf 106115557105825) (lf 51133398294557)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 15704850472) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 1612349146651181126)) (node (node (lf 6241624093) (lf 3490133) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973103722518) (lf 131956025983066) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 100344827939109294114947140) (lf 130307900350669))) (node (node (node (lf 1351813) (lf 16712016089) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 12080685108) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 47834326425623)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 12080783412) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 139103053717709)) (node (node (lf 10330428900450345582600) (lf 3522871) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751783085) (lf 105565599039546) (lf 106114751783085) (lf 106114751783085)) (lf 1477220814650114056) (lf 128108608659625)) (node (node (lf 2080595991) (lf 3440993) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 138554572243056) (lf 136902151184565) (lf 136902151184565)) (lf 5302214727) (lf 9298240007367613317292))) (node (node (node (lf 110512261243017) (lf 141304224522429) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912598055) (lf 15436128358) (lf 6912598055) (lf 6912598055)) (lf 4362592287) (lf 136903762043033)) (node (node (lf 46732801122323) (lf 3162395) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 15436226662) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 193520221159456)) (node (node (lf 7969822190145161560200) (lf 3391811) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 483379) (lf 126456722931776) (lf 483379) (lf 483379)) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 2214846489) (lf 3539303) (lf 2214846489) (lf 2214846489)) (lf 94902964506261946789871642) (lf 5436465225) (lf 1080995317913796814))) (node (node (node (lf 1679493) (lf 141304157634800) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 11275395112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738222010401) (lf 122610379350219)) (node (node (lf 117110136348821) (lf 3162407) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 119856968712216) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 13134568224772871192612)) (node (node (lf 120409073901723) (lf 3162443) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314768067) (lf 1941613)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 5839167571) (lf 141303419363565)))) (node (node (node (node (lf 1597575) (lf 9445818463007429755056) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472891) (lf 1531274456545656852)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 1917063) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 8389369941)) (node (node (lf 963857191877664902) (lf 3309873) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737416622121) (lf 102266661453876) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 15705342052) (lf 3825639465) (lf 3825639465)) (lf 15906480331) (lf 139104396091621))) (node (node (node (lf 188423) (lf 141303956185273) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 12885991488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401632412) (lf 188022327394326)) (node (node (lf 1812127763) (lf 3424531) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 12886089792) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 119307817394327) (lf 3440955) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751766697) (lf 119859250413626) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 136904835915977)) (node (node (lf 10805829783) (lf 3309923) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 14027448523) (lf 7584211023))) (node (node (node (lf 237585) (lf 140754468700348) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 16107217008) (lf 127005338443943) (lf 127005338443943)) (lf 516143) (lf 136903761928345)) (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 16107315312) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3293509) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 138551351017536) (lf 3959840787) (lf 3959840787)) (lf 43435877294147) (lf 9150634525732254580904)) (node (node (lf 4362346525) (lf 3211631) (lf 4362346525) (lf 4362346525)) (lf 11584834533905444192282) (lf 62127843418185) (lf 1076488969238724782))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 12483354682) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11806208975238779502624) (lf 122060556427466)) (node (node (lf 7822230220957885309060) (lf 3375401) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 131951596797976) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 3342667) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366442524836) (lf 16644735060) (lf 103366442524836) (lf 103366442524836)) (lf 1053962173263995074) (lf 68727060930637)) (node (node (lf 6644097059) (lf 3252619) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 6107619411) (lf 132507192074417)))) (node (node (node (node (lf 873787397950718084) (lf 203416228479026) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 1187845) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 121510330671253)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 32438747504683) (lf 2031751) (lf 32438747504683) (lf 32438747504683)) (lf 9445602264933327044768) (lf 68725718556749)) (node (node (lf 13745439023113) (lf 3473717) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 117659824472116) (lf 62125695672361) (lf 62125695672361)) (lf 8486430125394151096454) (lf 16040911047)) (node (node (lf 12684861589) (lf 3359067) (lf 12684861589) (lf 12684861589)) (node (lf 3825541145) (lf 15705358438) (lf 3825541145) (lf 3825541145)) (lf 14832738501) (lf 139104396091565))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 14228168788) (lf 2751782947) (lf 2751782947)) (lf 4362592315) (lf 14967038103)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 14228267092) (lf 3288703019) (lf 3288703019)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 101715094446217) (lf 3277117) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084346957107568115856) (lf 131953878499386) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 132506789388489)) (node (node (lf 12819095707) (lf 3457381) (lf 12819095707) (lf 12819095707)) (lf 864792845361676440) (lf 13893198023) (lf 13503521126143398363182))) (node (node (node (lf 368669) (lf 3129406) (lf 368669) (lf 368669)) (node (lf 1035923583082487942) (lf 16912523388) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 105565935583406) (lf 1117012018828214424)) (node (node (lf 99516071190675) (lf 3359011) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 16912621692) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 13060754226330580041762)) (node (node (lf 87421711769747) (lf 3227975) (lf 87421711769747) (lf 87421711769747)) (node (lf 29140480991253) (lf 125357748158536) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 106113677910169) (lf 3408241) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 114912858317001) (lf 62129856716849))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 13422878792) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 122060489179290)) (node (node (lf 2080579607) (lf 3522857) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 47834057990211) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 126458199326806) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755211) (lf 13429734148748914294828)) (node (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 6107586579) (lf 141303419347153))))) (node (node (node (node (node (lf 548899) (lf 132506789224625) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3506557) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 46734814781461)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 14630469639) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744801) (lf 6241869853)) (node (node (lf 5838725143) (lf 3309867) (lf 5838725143) (lf 5838725143)) (node (lf 12819226795) (lf 119858042454056) (lf 12819226795) (lf 12819226795)) (lf 98531217821735768159698950) (lf 61029808365639)) (node (node (lf 6241394717) (lf 3391829) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973103820838) (lf 125358956118106) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6241755205) (lf 132507057873101))) (node (node (node (lf 565253) (lf 17249018089) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 11274616837) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 120960574849172)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 11274616849) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 10330428900450345598996) (lf 3424567) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91882494649641645491191824) (lf 131953475846196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 2214846491) (lf 3318163) (lf 2214846491) (lf 2214846491)) (node (lf 11511056563710483300376) (lf 2031850) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 5436465227) (lf 8855504637150434525356))) (node (node (node (lf 79790579942186610048679940) (lf 1711436585126035516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154436131) (lf 15301640197) (lf 3154436131) (lf 3154436131)) (lf 4362592287) (lf 119311441764505)) (node (node (lf 29138736029715) (lf 3424537) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 15301640209) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 6241787937)) (node (node (lf 7969822190145161576596) (lf 3473729) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 117660629778496) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769540) (lf 136905372803273)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 16040845519) (lf 132507192058031))) (node (node (node (lf 1417361) (lf 141304224751809) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 10200743943) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 1558296054712647706)) (node (node (lf 99516339658901) (lf 3178789) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 109961363914776) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 1603340847750594628)) (node (node (lf 120409073885339) (lf 3457353) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 138551887888456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410416439491) (lf 1071986469458493610)) (node (node (lf 864779649611399312) (lf 3539313) (lf 864779649611399312) (lf 864779649611399312)) (lf 104466155389082) (lf 1080978823360118928) (lf 1657386792661942320)))) (node (node (node (node (lf 1597573) (lf 8892402629997261095088) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3408255) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 1531274456545771540)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 15435874311) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 68725718605901)) (node (node (lf 118208171548823) (lf 3211569) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 1612349146651181094)) (node (node (lf 10805813403) (lf 3539285) (lf 10805813403) (lf 10805813403)) (node (lf 1396149972701069334) (lf 16644784218) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14027432139) (lf 130307900350637))) (node (node (node (lf 1613957) (lf 16712016057) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 12482723845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 188022327492678)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 12482723857) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 88520954929301) (lf 3211577) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 109963645616186) (lf 106114751783081) (lf 106114751783081)) (lf 1477224663142154248) (lf 136905372803303)) (node (node (lf 4228112411) (lf 3473761) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 16913465468) (lf 101716973658265) (lf 101716973658265)) (lf 7449731147) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 139104127525053) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 1916933) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 516155) (lf 136903762026697)) (node (node (lf 29139004497941) (lf 3195163) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 1916945) (lf 11879686315) (lf 11879686315)) (lf 97926681079912863791333380) (lf 23622975520)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (node (lf 417827) (lf 15705047104) (lf 417827) (lf 417827)) (lf 8560262142083443769480) (lf 9150666052579048063176)) (node (node (lf 4362346527) (lf 3178861) (lf 4362346527) (lf 4362346527)) (lf 11584834534455804051498) (lf 62127843434569) (lf 1080995317913796782))) (node (node (node (lf 1417373) (lf 141304157634752) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 12080021511) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 35738221944865) (lf 122610379350171)) (node (node (lf 6641530511650192507012) (lf 3211559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 125354526933016) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 1603340847750348836)) (node (node (lf 120409073868947) (lf 3195211) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 68727060930661)) (node (node (lf 6644080675) (lf 3473779) (lf 6644080675) (lf 6644080675)) (lf 35738222026781) (lf 6107603027) (lf 132507192107185)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 121510599237829)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 16107044871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 6241820701)) (node (node (lf 963857191810515078) (lf 3375413) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695688745) (lf 105565196386356) (lf 62125695688745) (lf 62125695688745)) (lf 127007486173379) (lf 16040927463)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 131956697071716) (lf 3825639449) (lf 3825639449)) (lf 14027432133) (lf 132507057823949))) (node (node (node (lf 319495) (lf 141303956054201) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 13422362629) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298010295745849426076) (lf 1540278906820018198)) (node (node (lf 3422773267) (lf 3178773) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 13422362641) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 1135028616763637916)) (node (node (lf 101715094462601) (lf 3522875) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 125356808634426) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013063) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3375461) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 14027448519) (lf 7584210991))) (node (node (node (lf 368657) (lf 139104060407996) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 2031621) (lf 127005338427555) (lf 127005338427555)) (lf 516127) (lf 1117012018962530504)) (node (node (lf 83417800140907063963435012) (lf 3211553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 2031633) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3342661) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 1486230763086635074) (lf 9150666052579047833768)) (node (node (lf 4362346521) (lf 3285391) (lf 4362346521) (lf 4362346521)) (lf 105016045559979) (lf 7583965261) (lf 1974385))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 12885426183) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 11806208975238511067168) (lf 122060556427418)) (node (node (lf 1237015) (lf 3408169) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 16644243480) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3391821) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366442524820) (lf 138552693194836) (lf 103366442524820) (lf 103366442524820)) (lf 1679437) (lf 68727060930605)) (node (node (lf 3422904355) (lf 3449251) (lf 3422904355) (lf 3422904355)) (lf 68723570860085) (lf 5839151171) (lf 141303419363537)))) (node (node (node (node (lf 1089541) (lf 2040039) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 1089553) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 120960776315076)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 1342097980676988962) (lf 16912449543) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602263833815416992) (lf 68725718556701)) (node (node (lf 18143619768329) (lf 3506485) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 8486466154191170060422) (lf 16040911015)) (node (node (lf 14832345237) (lf 3391835) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542185) (lf 131956831289446) (lf 35737953542185) (lf 35737953542185)) (lf 15906480325) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 14362001413) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244527) (lf 14430036119)) (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 14362001425) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 122610177982670)) (node (node (lf 119307280490633) (lf 3350935) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855234388183685070992) (lf 16644522042) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455598217) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3506533) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764072) (lf 14966972619) (lf 132507192090855))) (node (node (node (lf 630813) (lf 25636487230) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 139271) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105565935583390) (lf 1794139)) (node (node (lf 117108257235091) (lf 3391779) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 1876069)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 126457259802696) (lf 33538930286629) (lf 33538930286629)) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 106113677893785) (lf 3441009) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637226) (lf 132505178595533) (lf 62129722499121))) (node (node (node (lf 647199) (lf 3260675) (lf 647199) (lf 647199)) (node (lf 128104447402149) (lf 14227767303) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389105) (lf 1810525)) (node (node (lf 47830836387863) (lf 3162411) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 127558718357668)) (node (node (lf 4093878299) (lf 3260753) (lf 4093878299) (lf 4093878299)) (node (lf 3825623063) (lf 15705227350) (lf 3825623063) (lf 3825623063)) (lf 7315497035) (lf 13429788193594314162220)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 102157552558725185994768402) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe541c98a271466219c4358a5b14a621745058893122e0dac1f483f7145e318451b804d0296121c24983df05320a5c0ff830504bd32c64208c8998ba27f2640ca571a02288c5158821105228fc6408a3310d634745294c819a2e28fa4deca370da613ec6718d110e21223652b8c891119246644989c30e2122366588a2b1a02288c0128023104228fc640881f14960d141b48919123a247c444888d111e23dc4de898d1a5a20ec6718a470e8632fc5134cbb930e262c444888d12c626f465d853099030ee41dd8a33144e207c525824508923202696c65319a51f963b687e49913295c6588a2b1a5a28cc4358c8914a534be501884099130094011881f14960d143d88c889a5b32c4515802500460d141b48d2b922e34a64498a0b1a4932ee67d8cba9a4f28344db4d258892217265fc025004232fa691c85d1a33310c3174cf793ee2652663c22b052932c667b8d0114460ecc01280211a3228cc6638d231962207c6168a4b147632744c3898b1112223447b89bd19c6291c3a18a27197f09141394cb19a02288c1d98d230ca6195451d8a37196232fa691c83b103e194c32a8a4b147628dc27d85ed197e34865fc862e9a3f28344c84cc79a3228cc67b8d011446219c4358a5b14a6331c68ec3b3103e30b45258a3b0f62327468dcbef10b1331e3298655147628dc64e86950bb2262466386c89963261c4448cb09a3333dc68bcd0114460ecc2248d19185a345a68cc6531a2f28ec64e8d1597de2172616ca1d003e03ac61683771a270b741bc4d11985e26da67dc72f0e7633ea687c22b0e7e1bea49dc9fb1275343627d870c9a1708ac39f8d098f061bea683c3f107a134066808a569a0b009c0118c8a9a07103c1ba48b187520cec24a48878106221c4584d01820233da3eec86108ee1f743674cff87ee0f4267ec5f50ccd33ee5258ce3148d33e64c38a0113553186013802118c133de4108a3e997f287401380250046007c30a867f0d2a296c42a885107d2109421484270eda28ac03a836d0f3e184448e8a47102e22344de86ec9963258c47b8027004a00846588273197d33d6363853099e7106c42b4cf18f2e01d2677c42510a923f644888fc99db1e0c4074ceb8f72216247cc9f711f133a662e89b699cf33744224ce598da30a2671c027004a3152670c4e30df1337e3cd8cb899bb2eec48d4cdb9776262266cc7b119af1b4c3864cd58da61c42669cc9d1475334636987b10e1d333e42c8ccd98ba26a2665c5a70aad33261858096998f222c4d64bef97de282a662c2e7053d330e278870c998332f44a145ab8b56216265fca270a621d2465d49399272103265eca01123132c60138021196214c465dc5d914a526e650089b899731e7403a48c99366232265bc4df0c3d32d64918cb3941a2502466c9f9119932c63978749149609145134caf838a1182656c67f07d22152467c9fb119d32ae6528916995318bc2d88858994f1ed442c4ca59126282c42e4ca386761272650c41b07c1327e1b98700993b009c0118c96993708ac3a286fa9933139403a4c978bda184264ac3f1108923ee44688fa9927207448b8a0d13d1324635d856b0cf9323e26c861e991b1e8403a4c8b8d2a1852644c369122e321e4498a0b10b132163568850990728044ff4c3b804e008c61d4c7d9246224c63e4c81804a008c1a28369070e2f4448b4c7f9112271263ec8f504e531ee115837498f315b433e4c7786d22486448892098eb0edc19d829698e7224c505885a98e3109c03a4c6f911e2632636c61118d726f44f1898a98d30da4633c98d18cb26cc48f4c639402261a630c5d90f6214c442d8c5d12c1317e601891c98bb28345054c5b9102056262cc6851089315e27c870c98ab1b4c3754c53921a314643b88ff053d23c64fa88f0989f0f3c498c89312613136012802306d1312e271855098931ed442d4969911e25a2623c78b10a531164318c43932a31064fb8a1092bb27d44ae4c3f8bea30f6280862e987717bc308460d8c1a28ea482c425093d22064698881120a0a7a61cc42510a530de1a383f706c930d636c85f7103930ce1a28395048a0da43888c31922e30be50689c2985b188c3128377034230ae2ce8074985313243754c278da61ba2612c7750eee018a611c42100e930562c98c1498430d145058a111126222c48b8941124e0d9c239811b0711307e37f86fb0b3e1e6403a4c1d8dfe1bec2cf84e698370acc3b54c198b2a19ea60bca0d11e930562ca88509827041c0828bc2982324a4607c9e313913036062860e981703141b44c0987c2301e0e28676980b05bc33b4c03911a26f2600c10107112ffe264860a97fb09141c34bfb8202034c318860f17f32fbc4c84bf78b421d8a5fac88912320d9a5f9c87900112fc6066860e97df224c4c24bed8e021be43a1822e97d7224c4c8862e97a700241098bd297d31aa403a4be7883e2f3a5f2c7650ed60b842ca807497c7159403a48a991522f860318bdf90f622725eec877019a2f6e43a800897b315b43b44bd781aa2f560048bd380c621d44fc889a97a328344914bcf8f261e4403a4bcd881e0f825e5c44f10b52f263b78bc78802210a5e2c56709712f0e125824d17830024041887913f622a25dfc8a901052ef64208bbb9116280a5dcc4b50ec52ede0728624976b08741bc4bb381d618925d8c22b0dfd) (ReplayFast.packedGroup 6 0x1ada625c74118953a4e7378acc9d0f3a1c56c4c4b8152028c6254e8b89e218ba743ce871d162b42748c9e313c132fe65f870e9d1f12ec2718ab909f63a362ec852a9d17021c0338a21011201a43c587650ec615bc00d84b5056a1be45f6841b1d13209c4294e87810e022473e8e8595b23a0e40f87d29d03390c3174e7f8ade1da273ece7915b139ee39e8ce09cf31e5405480a710ca39de39d881498cb08ac39686fe931b263463283669ceb13ec66b4e738f162b42738ca01053624cc1e74e6f8f6213ec736cd1910b139ae080839b1b5a11246e58388920b029c05283ad1209385e70b84709cd30fa44294e678e5a1be2732c38918260e1a455c8ab010539862bd855692db1c9c37c489b80c6226c4fc896d0aad396e562806500d21acc35b8e5b1cc137563d78dd49cc319fc5528ad90c9e191455c8ac10bea398473188650152029c56684fb0c5e26644d98a151c0a37566ea88109cc7381c3df8ad09cc317d456a85d90d92397e4d689f7132a36b272ec5f51b59396e3298ad89cb333343654e57889e0d3442e8de1071139563688e53936626c26ccc01902de3662728c5491571393e05280a30766194c7164e4d840a1ba2725cce706c9224e4c8889313fa2112724c3f71089391e07b86309c8b37041f04e439a3e26a2720c9c3112627f44204889911227fc4204c17903a09cc60b89e89c7f37dc71ec089010a1b1271bc7b110b1389605480a71c49222e4458d251c6e2ad41d68aac9117282c5088893111627f44e388410ede2b543a4872f15522b343698d7e9c7734942008e269c7320643874e37868a0e4405380a510ba349421d8ab509360edc1f48aa9108a084471aca0912420d92719c7e11c63282c50689da9c5f1f4c3b14e2d81d60532715c0a7014a127424f843b07d238a642e8e2799122112712c81510261db43d78e239082388664488589c3f1b2c4228e1d990626aa70dc34506c938660a786669c2f0fa43b688529b4313c46d04e0d818a383270ac0e506f5384e23486ca9c230efc07583c29c1f075c5524e0d89761892693c211184d248e69389229c17224c50589bc9c1302a405388131096203a703c0a9014e219439788129c0b1ebc42c4e0384c61f8a700c7290fa537fe05480a300d228842a4854f097637cc3a089c3159213b44498bb9136e37f63b686e69bf702a405185130e6a19242a74df987660eb46da8aa49bef208456c4df581a60da26f9c7410e9a2b245548df18da637be122870e9bdb17643644deb912627a41a2881c9bd3091440e870f18ff31fc4f54de79a36183a6f2c4491a4a378e1c38de19422377e4fb89269bbb28446edc9f7138d3766108836518be30a26ebc7850fa937563c28ad09ba701a403286b89ba3060c3654dcf89f637362ec862f1322224c4d486c89b9726644d9892a9b93264c50089ea997f09145544987997e261a6e3c5ed09f613243178bf90c1537166d68aa49b8710ec42e4dc187d221126dfc40f08c5223e447898d1b3934866908d9c9b7b084462a4dbb8202075c3188db99322224c4d486ca9b6f17b45fd4db5956a36ce0eb86ca9b63207c5664daf8bda36b608086309b570d141b34d9f9b3e0d9a6d4c3210fc5369e3d7880e9b4b0fa41b24da38bda182a6d0c7af0e19367e68f891699d333a43744d9d8bda183a6cdc1cd0d9d36662b8867c9293110c42e4891912225226cbc5ed0d2a183c66d88469b2b075c0934d93814e0294043808508c612725ddcbbb137536462ec87e09b1f17643f44d8d8876113c24d84151561362e1c3826308e1362626386e69b0f17dc43b4d858202360e21e83889b031db442b4d7f848a1c426bec6971af717c42f98bd49af304ac4918a0d118935de278854b0cb12fce0e880cf024d21e64fd887890f721ec2618bf29aeb0754454c8a9010535ce08086329ae304041c54d6f868a0e226b6c3b1053135ae0678366992f034c64b4d6987d611ca6b3c89b00c535961088c289ac7192432a8ac1154a35862f68d5f81a6183a5edcc6d0dcd21de43b8bda9abb13ec3174d5b893e2ad26acca0718de183a6abc4011089355606983669aa7152c55c4d5189921b9c635860a93b3020c3de88af134e27626a7c44310bd35364fc896c886712d42c884ec886310cc0378430990b21a46a58c710f3632126a5c85510a61abc66f4d498da62e843df8ba69a8f21146a2c9fd1126282c5e54c71885231c26a1c59b0b2e1be26a0cc150add34fe2ce84e69a7b16742764d399a6a1e7c3d08d389a7734d43ce879b1a732fa403a8d378852215269ac85110a6109c5f44d33874601140964d31836a070424d4be98d562fa2696c5c10b6a204a68ec42506ed32e60cd85a11971345e1868296997f22244d586ca9977094414a496793c6259a640c76d0df13186227885c985b0bb423b4beb85ba01d24dec44910b5223642a885306ee067c5e7437f94ae2234630839117d6208440f8a3f14960e0c1c0837f185a28ac1ca8a270e861d344de8a46985b207c5258821147e34045118c81185a28ec2f68027004618444c28893132227a4505862f103a1c1c4314c81804e008432986550c9a28ec51b8a3f197632725f5c3911a02288c410881f107628fc52586530caa34b451d8a37130a17b427d8bea98c322341c88a571a02288c07b8a19004a008c640881f104e20a452583450702)) (q (ReplayFast.packedGroup 6 0x1ab403a4eed8d9e16a43174eeb86f20dd40ce80f0983b307401786fe9dd3166c2f24d518da63542773c399069a10f41c349eb93d62072772c5270d913b8e10f86fa999300fc6644ee189922d8276fc03f0616096276ec02b005e189276dcb31165e2cd476cc5ef17fd3b5639d87029d93214440a81a11d830b642174e818c8a188a62fc21118be349a715c6d3173938960c9867a98ff13ec40e8c7f0e19229e4fc88a698bf317c1b24dff896a15c26fcc70d1a221b9a6ebc02b033a337a6e4c81d1b9218ba6e9c02b005e189a6b1c11f15b126261a383649117182c63586ea823f222c56a881f159a358c56486d313123b0465f811f0d4a2af42f68087011219fc3e987b11b8e3a1c55c84f11bfe2b426e2ce5b0c5d358e4c4888b1d8232fc08f86a5157a17b440f8acd0c5602a40518a65011219fc76a8ab909f63a047644d538296053405e8116989719546e249898cfe3b0440f811f197e1a9455e888b15a22b542f680871442022403487d31896212c4338833156a374c5088a0b1aa627dc50684bb1772139c4c489951352185432a86310d96046c5524c4b903e2b344458ad50f6232fc08f867f0d4a2af46258ab5120a21646b18aac9897047c65f86a5157a19fc4458c4b155a374c6b1ca11141627dc50689891352358c7648ab89ba7207c566888b15aa36d63d889bc98973b0440f8acd023e32fc3528abd11162b543d8867f137a17b405280a31422282c4fb8a0d131226544d4860f0c621b2c6fc80c5023603dc0a18aa4911732fc08f86a5157a39e456488651d82207c566867f1bae1d1c6e38ab8823f047c56a8dd315ba3b0440f8acd0cfe222c329864f154a2ae427d8e25107220cc39d8ac90da6312c7158db4989726b44d589f71402271c4ff870d0f5e312a712cadd1c4a21ac55a8ec783ae3a564d886ca9117047c56a867f1d82207c6e9888b0e762b343158eb1157213ec05480a7014a028c76b8815101e21ac3d78ab510b2284450586f913ee283430e8995135218d436580f703ae3a52445cadd0c562b2456686d31d622ae427d888b1d321c32758c7471c1d3a3e5088858989702a405388110eda2102445cac9159a02a405387af18962ad443588131c561d1c55c84fb1115312e3d780a9014e312c747880e98971ebc05480a718963a3e3b68e419082356e69489fc9897209c408411f903e2b343d8811e93930c843f4411f8cfe390455c8d5b103e2b347608e41157213ec33f8dd3023e312c50089ff13913906760881f159a2b746e9811f0c563b4c7078ac90da61dbc7208e5109761b9c4db8a0d138637ca720cadd0ede207c56686d30cfe39043864c4b93561c343698ac9189637b455c4e518152028c27884fb1ca1272633f8ec1103e2b3456e8dd3023e1ec44e488410ede2b246258e8f157225944fb89ad1bd927264e488410ede2b243a0874315722aa427d8d5b048a1c4a6adc9c3141a26a46f6411f95ba374c760881f159a029c052867f0c2e194c3278aa51572176427d811f102e3ac43d8870d138a270c5008a0d13fe26a442289c90da20fa441c81d71ab53ac605380a3106e20cc4e48a0313ee25944e3852f0e22011411c8ec6939321043b6876f1d61047e40f8acd1ba6193c55c8ec109f617643298aa50c2e2b7433f8ed9140227fc08f84fb0f623b6c386411f9386272450689e3135225844cb811e9db71b4c56488410eda20b437c4ed992c6264c4d5811f8a5e18cc08f86d0911f034c4478a069daf1e0c5684ed58e8215442a784d70a45354e05480a31422282c4fb8a0d132a26a43178ded09e2354a676c0a9014e1efc6764ed38c9e312a766c76f1d993b4666d860a9d9f27dc4c44ecd8992182c5decbbd13113b2e3f0888913b93b266f68ad49d8f0a5c5544ec597761ba2761c9f71375231e4fb88c69d5f3abc5094ec19bee2b0275fc449068a355c1c98eb89d7b27dc4b24ebb830a1b2a75cca031d6f377c1c4492d929624b275ac9f71d67284442d4eb18df22b22757cc0f0e193ab63d787649d570ed424a4ea981820f82753c5d91d4b075c3684cbf80ca01a43598cbf15b13a7e10883689d2f13ec743c62f0e1a396e60789969c1f02a40518a650112153c2a884d50a4538267488946997f3a5c7078e871592396c33f8e9f15aa375440f8acd0da6216450889f7138e32fc6ebc0a9014e021c0448e091bae205265fc749197d375605480a71ba93a7e5628ac91d3e3a9455a4d8d814e02946c64ea5920a2ab4410881f15822b341a28ea38bea310636987b1103a216462089ec9d3f3a7c1f484491a4a284450589f7141a271c4d489411d4620ec40f8acd1bda1ec46f98ab89d470e44239847103ae0c8455283bb15513a7e56488530eda112405480a3103e2b343d88e8b10ba13c450989e313c21f843f185d906422ae4554874d0a9d383e7078e9d90422b02745ccd91bba2172707ce9d1d2e2b144338ab510ca2b5472d867f0bea26c46928a11141627dc5068995128211246f68ab91d1602a405280a30a92153c30e874d15520c8423b8835029a383a74ece9710ce2ad44328ad51d0e396c33f8e9d1d3e2ae42ec8ea18d9226c64d889b3142a349274fc3910152029405185490a9e18743a6814d15520e945524e9d959213c440f8acd1d371ec466c8e999bba216274bc06500d21ada74ac14515493a1e03280691d0e) (ReplayFast.packedGroup 6 0x37b45ab8f4f1f0d25564b281250876207c5b787b110422da44308a1313c627845078a0113fe28444fb89c7124e26ec1db846504c22aec51d895516da1d0c791883b16363e247834965824a10ec40f8b6f0f6220845b488611426278c4f08a0f140227fc50889f713da271c4b2892713760edc5408abd08b2116c04b85a508ca098455d8a3b14fe1214414848710ce209c5bb895516da3c8c58d8345186a39941cb8ae91aa601345ab85d91f15223620a8f23111a214c42a8d031dfa168411380749f3738c442d4f998f0a214a7cbc4151972127a7cac1df093d3e4e2e385b910253e4640685bb10293e3e2b587c90ec53e366d68ae89f171f843b686f90df612ec10f853104be010c14b4f89868a208432a8b691f0f2ba47c2c397180125563d88cd10da61dbc6138cd9049a1f843738843059217644aa4f8388aa216a7c0c04d02993dfe3af867a9efb0d9448dc9f712353dee11486fa9ef3063c24c4f2984723ca27bbcf6113b13dd63c687630b221be27b9c1bf07c132e64298cb910a93dc63c3878900e93dbe5e788529edb0aac1ef48a7914e020a7b5c55f0ec53da616a82b6824b04945ba4f678a5e14c425084d09ecb1a6c7b1c40910893d8617c82f7070d3d7e067840906cd3d4e0c583669e3f19d45b54f1b83fe0f7a451c063134e228a4cac5f50c5d227640b86e68dfb1a145b541258dfa2af451e83b71042049444e8f1f16e60cec24b83e9081e104c2088b1b00ea0cec7a287af068a2da41db8b57103e3d4c5b78e99142213ec4fb8713132a246c11c83831e353d4e7028f45901a166c4094f1f90422da4092881f16de1ec444e86fd1e0f2d5c27d8f1e932b26544e38f069e3f176442c8c2514221db47a989f716da259437c84bb0a5530962ec8e3310b126be4f089e3135d270e0dc849c913b28f455e83b7024a3d145bb882116d21bf45ab87430e6e1d245b68b6f16e613ec66c89c51386280450689ff13b63c7a092c3b70dfa2d5c1308abb147629fc435886716e62ddc2ec8f5f10b228445098a0b13ee278c506891b12ca27844d487e10d921db43b7869b107e2db46128f230e861bec37c889d1636081425d89fb068a0dac298889706ca04940234f5f90d62dcc3d8881f16dd3d761a28101072e0e2c6e586349eab320c4c94f4793ee25942974f45882a214c42a849709320b6c2d0819b00e91bf637e83b716e93cbe3698b6c92ab12844aa4f21912e21e643c800892ab1f8c3f083230b02245426689a712a93c661918bdf80c62f7c487495393ea254a754c2eb05d20e1a37ecf211d523c643a28f2316363d547ae831306760cd45b98b7515d22aec51d8a7f157a28f440f8b6f0f623cbc20980751e8e3d1427082050df93d7678c8f550e8a3aa455e8a3d092e1274209841100ea138437c86ff1e2607843c6821f07ce024415b4f5b818a0d9a7acc81b1b593c6678c8b749eaf25f44a8c9fb12a13c667aa8b6d1d522a0455e8a3d103e1d345b78f1906260cec5b98f530f623d12797cf2f09313c6624b849d081e104c2088f1303c20f9c0488f271e320a427aacea91e9e2dd27a9c76d0ede2ddc7a8c41510a53d3e3a68f4d8caa20ea7a5c9f7132a18c2754cea916e93ca63d78f289e6302fc0c880f29e5318d427887249e4f07fc11a4f15809a050a754cea91e4214941308abb147629fc40f882710d620a45b78b730f6221645088a0f13ee280448d89ff1e2a2db47918b1b1e4e0c4c2498f451e7e1db457486fb040a3d1a793cf2316360d1455e8f2715d23ca41cb8f309e4f3c8c5408a3d009a052479f8299032e124410f80f300323c9a78ac86b1e2a2dca7a4c5cb09e2153a7a3c39702020d143d88859142227dc48d8927132a27b41b4838b071218d461a80c708ae14045e14f279e4e00727a2c8591e8738c43f14f418d8e1fa279fc04d0caa052a79ec68510813cee0808ae89e6b08e41484f25988636b2754cf210c562a0479a8f250e8a2a0455e8a3d1d52104c208807509c21be43c68b709e7332244214f359e6a2dbc40f8b749d53125475481b5022d3cde16883de9e6b3cd45b9886b16e93cd65b6852504c22dd478ac7b108ca2aec51d886716ee1dbc42c8a11141e284c78a89f71402278c4a989bb138e27fc4f089f5184e334442187e31222093416483229e4b123c7548f25022d3cce12586db0e1d3cc655e8a3d07d21054209841106ca2ddc03a820509c2210c37ec76d0df93cbe78983e09e5b0aac1f14f2b85660f7a794c3e11e261252793c0bf07c13c960dd83e09e4708ac6814f219e2e2dd278fc7b10ede1f8c421831307d2125a78ec40f09313c6e1b2820505213c66100825e9e2f20845b44f1189e23c4278ac7b10da6284450989f713c626ec4e389e10dce33643f0858109421332789c1b3031e0782783cf070e193c462e585489e1f205c3874f0d8ad212e2785c7450df13c262fa8b6a9e0f205c3194f0589c21be2678c3e707be064c5f247a58f3233c23d1c7a300e61e924acc9f912b13c0e37486ef0daa1332780c9f7138e1c3a77fc34d089e0f4277ec07100de1e9a77dc6a510aa32ce33b867505c2064c60a807488bf19fc365445d88be024422e49918736075c6d684731966264275dca03135a1a6c75d88449df3115c42e4ef79c662f2a77ac7131d6b3ad44e34ef38a3616dc2e2880e9de30c2415b4eef8d5e))) (q (q (ReplayFast.packedGroup 6 0x3f262dc85c30a9d3f1e1598cf09f8b295c54d8ad717562bdc36586c903a607347e1c5d70ba222a27e0c63102022bca7dfc53b0a82203a7dec0ed08460dda7ddc1010c693ee630e84b50cf53ede0dc81e09f6b1e9403a84e50e013ece184830d04053ec66308b3e9f5f0acc7b887649f5b3dc43b14fab812a16fc3b58a5d05693ea62e185bf09713e9e0e181149f4b31845714fa398c22cea7d0c5b90bd13e766308f9c9f3f06fc0b84f9d9a4a2cb2550caa117493e5e59c834d089e0f3a7c5c5c70fa63e2604886c48d8300b401583788d7f1b0404986be9f0f023c04586c49ea31fc43fc87629e4f13542a44e3f8386045a029c0a300a530d61cc839b15bd2a863b78b9495331a145bc49fb93f62a644204a9d8c4a067c30f4a759c7e1a8c53a4a9990860fdc3428b1e952b0cfc16d8a91859e1d92546c4b509b229f2538c01714e12a2666e8842950b01c40b84a818c5a0e2a53ec76314ba1eb253cc701141b07fc5064a758cda1a9c52e807494e30394536c37906ee0b7411849fb93f62102534c347073e08441b24a65887a0e642384a638ada12e252ec76305aa1daa50cc1d7074a11e2506c2d1045d282e1a6843d073209141c38cb508e128065dc84e50ade1d8a4fdc685166927e61078c2693ef1b344d787e893eb0d1461a401d94aa00724f8ca4113e127be51e89ee93db28d44f649eb94ba27aa4f4ca5913d1278e52889e293af28e44eb49b5945a26d24d9ca251365269e52689a6934729244d1499f9452267a4ceca31133926665228998930728844c1497f943e25fa01dc029007500c650d8030927f007c49f49f3805a3c9a04bc2fd1415014e0148052809f00a4027405180520142024c09b0091011e04d80468097026c025404980660122023c033008d012e019804a802b005404b40138026025a008c011012d007654c801c93e32a1400e49ef950200724f6ca79003927ae550801c93d32a7400e49e3952a00724ebca7d003926d6538801c936729a400e49a7952200724d1ca8d0039267e536801c933b29d400e4999951200724c1ca65003925fe531801c811b023400e408b81160072020c041003900fe01f801c807700ec00e40318062007249fca190039023e047801c807b00f400e4063927e018a004c93f0011236e49f88da8107269c0414883934e220a450c9d7114122164eb888490ff275c43f497993ae25fa4b9c9d712e5244e4eb891290fb27d443e48e993ea23a2460c9f5118122ee4fa88ba913327d444c496f93f625ba480c9fb120122e64fd88b891ff27e447f48ed93f223b2471c9f711c522ce4fb88b2914b27dc4524977940227aa2c6ca010b1912c650084b0916b280445a40bb940202ea4a6ca01133d24ce500893291c3283447048ad941a22b24a5ca0d133923764a588dc915f252c4574937929624da465c94b119516ce4d985b2921726cc4d149099366266217dc9e305f507ee4f181fa903b27cc40e48e593e22072471c9ed103923864f4881c91bf27bc40e46dd936a1b722ffc9830bfd16ce4bc85b28b1b25dc2c644b1929a12c217dc90905f5237648582fa83f7238c0fd48b591be07ea459c8e103f522be47281fa915b23740fd40bb916602ea452c8b50175020e4578082914322b40414063914a018a44fc89f00c5221645080628013221400448839106002243fc87f001121f643e800898430e5c6104df98da637e2609c03518252f0e01b8bc29973029465c4ef380823bca69dc8691a7521d601288749d63193c7584bf387422fca7a7c3bb1e9d3cfe1dd8f3e821300d40844327813e0c9a192c09f06490ca604f832883b302740ec40d980460362191c09f064508660128218842b009410a4217804a085a127c037049d140e01c85028a0f00e4283450580721412267c027099d133601384cc89a3009c268404980420122023c021008d176e05085da8097008402540d78046035a793c2d11e4d3cc64338f509e470eb46814a0b814e282a78fc3a91e45241643389049dd302a47744ced8e4e33b269fc02f1a7d34f60178d3c8bd302a42f445238082148a28dc0410a35147e020851e8a430104290451d80821472275c02f09d5014e01d80528bd702a42f545e5815217922f3c0a90bcd03be01580ee81e300ac07840f3805603ca19fc0a7067d0cf6053833c8687029c1a141e5814a0792027c03b009d079e05281e680a300ec02841e1814a0782089c03d0225045601e811484bb00fc12e4259807e096208bc03d022d139e01784e681eb00ac07a4341814e0d0211bc02d046d078e05281e284b700fc12d425f807e097a276c02f09d913a601784e889df00bc2774235805a08d2118c02d046108ce0168232845f00b41174f13814a3c4a783c02b1e6137fe2c88dfe886700bc2194d53843a089c15b48758da61b6436d8009042e21d44fc88e6986b20641a782150dd1282e167834093ff1e3437d49e183ae0e8423949c783421ae40398438937721a47cb4965809a052a092c12516e925562b58674924f15ac3b4488d8bba1522092c12515022af422c845b012e10ec51e83b7111a0cec43587491a5a3e443b68f931f2e2ddc42e8a0f140227fc420867f0d0a3c7a446cb73111a25545bb488d96e62594092843b103e2dbc3d8882116d221845058a0d135228444fb8927076e2af451e8415111a215458d867f068a) (ReplayFast.packedGroup 6 0x22444c483670c5e18c41e889e1004a081c0568039095a0544818504f8bea31845088cf70c5e13c482784fb103e4132827d04f16862d3c27187410f161be2827d04f0c9e3b4c2718741107615341dc804ea09f2d8451c8ab9203d41365268acd169a407c5ce504b8e761bea821cbaf20862ca2813c00910ee257c45b85051bda1a1c3419027041a359a81ecac114822174221903ca0872c441e58b8f142e22448218933197a0d1c300904108860e7c1f589e106ce0f441e7898908e205440aa81ed041a0c54628c0d918a222da823c4dd0971410e50783cb90ba110c82042f3878a0f2c1798b9b16122c841a390471422285c48d8ddf1122410c5a58d8b88860e7c1f58d8b1311410e5248ac92085412618b87e6a08f2924564885d08862d2c821d01f17290bce1e283cb05e62ebc8218b28a08b114c22888a8a0470d1c2fa8977141e217422188e51216242447089171352408c6e4504396223f4c820cb53207f296456c901f174d408e811863085e70bcc5208b85160a2b0458e8fd3207b2d1c81dd01f16fd40e608d86ca85e70bcc5228b07158a2c7c5c88fd3169240ce80f8b8aa063036443f88bc97bf2f7c1934f418cfe215442883e90eda1e1459383211e8211d2800caad145a40c2179c5f520022bec59582f32066217481bca11206b0d344715033955a28b42218b172063407c59242f3955629bc5568a2b145a17d440c86d50dae2c9480f8b17088621745088a0f1426285467b8933129a3a44729862f05e619fc22f8eef0cca1b2433381d5057615e4815c15517a90bce5558a6f1456215442883e90eda1e141e883cf164e054c0aa8da910fa16c417988aaa00317d41a3902b16262aa4514900112ee283c42e844315fe40b680f8b0ca0570d1c2fa8211089e40ac42e8a111fc2238a804ca0f10b93f8636b86d50da617d45088a0f1d8633dc4a6862f0c62199c332803906fe05547f09008a0570d1c2fa8601205a238447289a9122e2424810902b0c6140b633f86d3205a40be40f8ba2a05b084442e8a11123621541f48395131140ae1bf8211068e17d43438683072a36b4082898906d203641f990299176227a811c1b1204200e422888590b62228445388bd11b2409c33386cb02a2408a813c3470d0e1a0c6b383f306d6262405683a301b140962ec852ea0470f1c0ec83a313114086050809d0d9d407e80286af0d5a40765e78c7110a5403e4a68667201e199280dc34512ed25ce46989730aad406656280150022004c4cc50179ca618bc80ad0070d91282e1908a0aa027133c808c00912ad401e25685a90c1e182c06685270b02401a7edc92d070d3b6e1a6897692e30d1c4bb43cb9fb60f2c5988a2f14e62abc59b8b15166a2ccc34085ef12e2318c4a68edb0c16367433386650a4a130c06a80cd201e242468f8a151352217442c86cb035616bc17c8fd102ad403e31786311fba06b44bb81570692403643e88d092e32cc459a85ef0d022abc53989931356283c31786310d921b2c42e88590b5206a417c88871142257c4c088d32016199c4d08ecf1db6182c4b8852509961ec42ed500b835202d40bd815692e32cc459a85ef0d023b6c3058525098614121e5c97116362c845158a6f15562c7c58e86810bde3fac631894d0c16199c33284c90996130c0a98155201618bc4848a1510ba216422883cb0b5e2efc4bb86d710f1402e2d68fdd12ee0d4c7f14fdd8da61b5c7fb4971868e3f745b68b0316d22ddc7e98211168a2dac2fa8a7f157628ec51e8abd1fd626e44a689770da61b5436b8b71200a19fc333866502a6055443c887d12e240243178909142a217442c84510b5e2efa804c5ad1fee155c263857f0ddd4016428885508522f3a7eec3471fba291c5458ac716f62e1c34085f51fd6318c4a689770c1636743338665094e034c06681530af6401431790030b5a401e267894f12b221dc36d8504a00b242468f8a151352217422884431fad400e31785270d9226a47f6cc5d18c13f761a38fed0bde3f747f5897720031b4c40f8b0a9fe325dc5074fdd9fba3fc27ffcc150972167c2ce88509ff31db44284fdd8bde1a047fc8993135618bc31886c90d960dfc0d48395014216a401c82110bde3ffc36a86d71fea26144c7894b1242199c332898902a205542bc8fdc9feb1b5c36a86d30072182c6ce84c9019a3fd27ffc0a1042217bc1a388e311ca20744d08c6f1242199c3328d9d14d226240a8857901a60fcc7fec1d91ff7221446c4ff98d0217bc1a38c63197a25344bb8c3b0c16367453486670cca1b4c36a86d70992132c06a80d3019a054c7fb862f1a3e26a436486cb0b4e07642ab897311b13fde01c85ad1feb14147f9c00912bd3fc62f78feb068e25dc3698fef903e2df27f6cb0716f20e542f6821115862a1c5218fe91fd7283c6304fe9868e318c65e897706d2262436a86d701aa03341f988771ace3f9e3498fe58996182a7f1c5571fc321f44b84fdf8da625da7edcb7514ae2c4454d8b99171e2cfc5c18b290d0217bc1a38fd31f6228445078a151d9e238c4a68e531fb636727eec3f317a93f6e36a86d70cce1b2c057817d01a621dc0a98fd991aa07627ebc5ef0d021b2436585ab114223640ec817b03063f56333860f1d9e26827e9c443195629a27e8c8cf177d3f3e4b7855694d30fac5344fcd869a0e1a7e5c685171d)) (q (ReplayFast.packedGroup 6 0x224450789331422246c1f5844314d6289c553865f131216341f98554a18f28a455490c69df7110c2aa885c922717b4318458d87d6073c23943f387e628a4554834704260afc58483cf1a72110c57f45559422246c8628a171122283c499834708860fac77d847107a20f3c4c48367010202bc0f6815911a2234c474887d1226221410b84c3064a1a4c2aa87710bae1632864c5ed11c5431e80e8b0ca18b0d1c1fa90c381aa0d9a7e8c0cd03da316a77dca171122283c4998a1112360d1c22183eb07a20f3c1b38471015e05641738fd087970bcc77d83cb175d430600a8011007d42fe1b3817d07a142f63c19090a1771e3c38050b9808a14c2848c7270df50f2e1e58b74a0c31dc42eb87e0a08308443698d270f7642421e5cb1107960e7c82043cb962241841e550b78f1637fa85ac2110ddd4186352885507d2374c32f8a1102f6246c5a9898915b234e41088b989df70bcc77d9060a16320845c2417b942e224450789331422246c1a3844307d605ea819c063134a1a8277dcefb20662c0a659c85519662142819ca3d157a0d1c32f90b116da34e48198b44a16328f455e8fd3168a2dc480ed0050d521aac80e4efb868e0f14712882121613896352885510a20b846e98efb1c4a1e2c3cf80750326067433d8627216716fc6ff50b18d4a215442882e107d20f140328e3d085e19dc6c6814f2117217480bd08907a13896352885510a20b846e98efb1c4a067403a8c150cf602fc7cf4e2585c21a946e986230c4e193c2cf84e900ea12d471242f385e6405c84550af848a3792856c6810bde28445078a151d9e238c4a68e530c161b5436b86670cca1b2426581550b4e3f8a344c6891fc9422649b8a16a0d708447f4420d8d0217bc1a38c691abe081c106898518c6252c47089ab0cce1994364815102aa12bc2bc8bd4a02f405c179906b211142ae34b869317c141c61a39070a1530da4846c8170c0e1baa835d08d20d63182853c7b117954296103820d1af5428e2788cd8a143319c30a509f8d0217bc1a383a301a6357c4c2898f1296248433383c706cd42761d18c6981a631a46af506b942a394c507894d14223b3c1a383c510422dd452b8a9b171e17bc34088e31abe199c332815102aa054c2a98ccb17322e9c835878b10a621443b481a105a60c2435982b50b3a07fc3804ccb895e3f4c36b88790012235c4ba81d90d9a15e4665509b8e521bfa84cc5f10be621da84bc6930ba5425682c909396961ca45a64bff8bde1a045ff501785e6405c845c821165141362fe887ca02f405c179904d211542463758bbf0b122f82847c77f00c6274a826d04d10422e62826d059209a42364108baea09b3f4c411904ca1170bcc844c8211621421e5658a8f115142161088e0ca10719fc3644e0d937232f43758e0d06d142062fd8976a0ff090c11f8bc0a0fb0fac1b3507b8b96204283bc6470c3d405e80b9077175d41e634185d2a0ef296456c8d41174d174e2e986c8a0eb1bfc37c82df045d41ce6a185e4a0e30fcc837c20d06c940ee4ac894ea02f20841794a19864228626a0c78b1a823bbc4284dcd974a17645b04d418f42214c16e82d30e021d943b484dd0b82350244dc8e30cca199c36c85790b4e054444d4a458e521cec81d85d9173d0bce17986df148a37345bb8b9116562a7c52d8b850d020d1c63090158bda284450a8ecf19ee405c4714dcd9b9a2e0c6e69014a0db394c364501596522e3c1a386df202a21643d7906b174d40562fa8a11142a3b3c67b88e31ca618bc318803906fe2dd43409014a0d71e2c3b1885110a630548314dcd9b9a2da45bc868120d641a45bf506b8e761ca43a08b8116fa2d64801c7b1199e37b26e6cdcd20d22c948348b8b20d2400c82c8b0ca0d31e2c42888530df21674831c1a10d65415643f88c2a007400c4848a1518c1400e2fa86df0c5e18c41bf881f00720d1c5b7868120c631826e6c73b0e82400c58d8b1f20aa2c9c58c85ed0d023732801c7410e521cec8018b6b16b62e345c490658bda39ba821cc4310b1400e2fa83470e821cec36f9003208618bc318837f20c9410e4c9890918c6285442e885908861ec48218b7320cf034c340860ea0cb17d401c84fb16ae2d8c34087b110b2418e5088a151d9e238c7299014a087242468f8a151352217442c902108a611443d88b73152e3f5a801c5f50e521cec5b7903b173e1a046f689ad1d9e33dc801860a948b0bcc8218a4516564186589905fa0b240ba82ecc2110b9416e4488a16a0b331842278395048a415a800ce6f16cd2916522900115f5415e6f08fcca003400458b844310ba28446ef881f164609141a68399070d41563948741164613ec58c503d86420e7c238503b8e521d045af4d8b877220ea522c347148a2c1481e8a11142e246c6ef88912076362c5a3503b9582290481d502d872a2ff2522c3470c0240b45838a45169240ce221839f07d621745088a0f142e246c499889102f70d9c1e889e108e605ec05781a702b20364562c8bb11a129165628a452065413e2278388a05b0d1c30085f5209e289c535902d15fe110c1f5885d1422283c50b891b19ee238c49988910c5e0f3c1e889e1095a07e40a8815510ee22dc06c905387260d9a816ca29155240b2828ca0f10b1413e2fa83470c02413c221839f07d621745088a0f142e246c67b88e31266) (ReplayFast.packedGroup 6 0xe247e6811b047a4264307515b955a004400a80131369456634a884507f60fe464a8841089e2aac5158821163a17b442e8a11142a3b3c67b8e5322af368c31886cb0b12221446c9151835207627dccfb905e6455c1ca91508dfb1a5437e51519f720bcc8a89157960e4556227914ca2a30bcc2278f4122a1454e4108b78a2a345346274fd9a04243b436588a703063f627afcf5f018e43b43648bbf17c221e42bc85fb0cc9453e0cd814ca29b1a1483d4a5f8aae25d40318a5f0011452e2bc86c8a29316bc2578bc0a27b06b405a8158a23f173427b852ea22b0bc414f4fb9a22a197c1a382f307ee113c88f8b03227a21745088a0f1236320c4998e4907a20f3c33f814f05362c447dc9145872e2b7a7dcc6530c46187c40f88211f72031406f86770cf6267c8a2836aa28f004c4cf513d944e2a9c1a383f7217e21745088a0f1236320c499898906ce39241e883cf057e07b405786991146221448388d3227a056288fc395223d45162df82050d8a080c048825ca287004c4f4511f8cbe3d04627d0bf068e0fdc72488430d32313c42e8a11141e285448d89331ca631344c483d1079e081c81088a3223d450649983d0a17f0d1c1fb90bea27f3d0432f834707ee39244218699189e2b5c89f511fa23e241c89e513f90ba2844507891b126631344c483d1079e359c103911f11fe44f603e829ea17f3d9450189fd123624c485f4f5f9eca33747af4c4f868e313a814d02901b144ee5038e530d95174e34c85d2a27307b415f829ea26f03141b551359776210a899c0ad0bf218c2895cbe122562efa898c8d7177e0764897c5cd0d9d44b6322865315d544ae87685ab0d323ff43674d01804600846808128a253247c4648128a24f138c30f5125931241c41038bd4a24717e405a8630a243137430f511f868e41c41b38885015e234c0ac511b83b23bb288ac2f321ff113c87f510d919a359a627d0710582313c48b50ff8d2a41ee7248f41994a27f2440cf41040e22027a0c347218a0d9c066815897e317cc5f84ec9981e237a6ecc6d31bb1385e2d8862e9a33346467543cb8ef61de45ea42f3878a0bcc1e58aad1656385c58d8e251651385e5958afb1652443488a8b211c2e43fc1cc8b169c2f444c42e8a111d86284c74890ff162e285c4488a151ca63b3c5558a6f14560f1470b87af1d92083c83d8b2706421edc2388477164a0fbc0e78f411f861b2283dcaad145a446c42988510cfe2fa436482d920f53b267649118a23b1ec440f8b229c2f33dc2f6862f162e3b3c7618aab14de28ac1e28e17164e3b24107911b10a621441f4867f08e611c43648da3039e075418a85a9099622a270bc3211c2e36a2764cec910a2446e3c28b249d932ab4516867f0d561b248798cdf0b962c6442987471d91446640f9117964e1ec45915115955a28b41e28d39162e0e645568a2d1a7244441f48b1710ba285450b8e53112211c41908b270f2a1cec76488510b96420a889c8211639444642a88530f422fa2887c0ad0711443622190ff162d442e36b86d510f143fe5568a2d203a2c921e5c3cb21fd44268558d5f1a6717c42f9887899eb247c4648c6f123a259c60180d3008a13248798cf51a65441e792885ca20b091482bd05710b5440e10082b4a20321f40d688d102b143fe589905f175d43f642e906b141d43ee082887687e723dc13743cb87960fcc17950ef913208fc0248272a18f0fac8654d37931a3672303c8e1136e1ba21f9c3f31622181c1f9839f16a62b6452c8d371a6a2f3c5d3460787e643bc30390c6a1ef026c04f82768c0f113c87b860710b943e64118ba0a1e71324305881718510bb617682f704dd181e8798ad715362b6452c8a57068e28445078ec3123641ac3038368a1ef084487950f5894e25da879ca5915b234e45cc4607902e181c376876d1a6943be1f990ef162143c630584bb0e0143be32f8fd110ba110c5a950ed8b561b227e8cb531ce7284448d9071218a0d1c50b8891141e24cc22183eb0b1a11c41e883cf13120d9c18a8fd087e70fcc1ca8e72a1a326ac6f650958a4e1b3a739c3f3212a39cc8684fe990422dfa739d0ed1ce63fa408f8d8d10aa21741f48a11123626227f4d0ed18c21db469b83471422283c50a8ec31236394c62686e9102e40847f48a1b179e2a4a876c85307d243ae4c490e99fda245a871c14f0ced436e40f8a4ca1a30f1486d83f3212a438c86890e794223182872c4c90ddd434648d898907d20fac8688854a1c70f1442983e91312245c86ecc5d1f39425684a8c60a1b70194033811f085e215286cc7b1169943364108b80a1272d2c849873b0f622d4284ac211004a0d1c866909508a64362866d0cd1ce7294486d8e731591436e69b8d3921b943365088cf710a2438c33f85ed0c5e00e480a50958cbe285c4488a0f1266284410890cd1696436c1088b4b040a425437d4d378d5634da871c85310a2109c08f8be921c3208452050df90422dea86ecbcf172943661088a17112216345a590d921b71e2c5a750d9941e24cc5088ddf068e214c1f483d1035a0e22528ca490f16294286bd02121ab3ff436550d38fc61f8418b8fc2a1a31aac867ca35179e2d3a866c91b218a0d1c22183eb08e226241b383d1079e0c5418d8207019a316a865c0d313c233041b3455585521d921f9d0c715fe110c42e8393142e)))) (q (q (q (ReplayFast.packedGroup 6 0x113c7a9885d1422377c1ca8387048a40ba7a9c44f0cbe081c300834705e6219c43286a52066216c5088a13142a45a448d8ddf1d22394c5a88f5315ca194c31180c5072a0e1c1b4836704c60fa46c087e2a16f42d45a54f53956628cc32f8601068e0f141d18d6b20e242dc3278b430bb237b47a987e0a16f0e8c08c86a50c46187c8bb80c522fa0da41b3867b04220fa42df8b4b216e215a89fcf9f0cf540ce179820710ca219c81990bf96a242963d8906b903e2d32819c65f0c0245a442e50278c9e449a106d1850ce9081e179820d107a21bc5888395040d3d7e3c186f8840f2b5c54d8a57162211941fb8347204e2e3c7e5914d1c92114c2288a0313fa281c48d894b18ba394c61b836720e2081c7af8fd8a04f113c85f844f227d0836588839504193f4638088d7941a1da211dca0d0df5083611d8c6116ea2b5c54d8a57175e2c4450a8e53141e2534508891b1d9e0d1c86288d7171e17bc340820d12ee1994333855302aa054c6658ba717321e2c3b48a0d21e1235e1798c6104762ebc58888d7204d39ce85286030bae1b2246bcb1116ea197c7e888691756284448d90c5068e40cc5ba8b110cbe39cc508891b218a41c456b8a57142a394c6ef834720d62d946f685d921561b3c46b81d908a6446e0d48388a0d71c1432f8e731422246c862907115ae2a6c52b8a0f068e14944118b830bda41ac787ca1119ee283c2f6862f202a25dc85584ad11ae256c7878504a0672b5c54d8a571422246c76780d306d208141088b9911b212ec8c6870091b318543088693214908ee63088d916222ebc11d9027a0b22e827fdc20718a108ee5888a1112360bcc11d886916a60fac1cf8fd313122e641028dd18e4e1e5437d423b84762c441798873175640cc2328dd1171d3f16343918a9ba3283c1a385f512ee1c1456b8a57142233dc31784ad072a284467b85f50c5e18c450a8e53123641c46e8889b0d062f8446b895b1e1e14142ec91510d9d3c3e50a8e53142233dc03f911a91371b2c36481a903b2175c7fd423b971e2c4450b889105e645ac5a9886904762e841a38a1112360e8c6b5907117561ec4813811915ae295c50a8e53141e25346ed8ec31d3e2d9432191910cfe3f1436482431e1e226a813cbab15ae2a6c52b8a131d22284467b8a0f170617d4318897701f603fc36d86d922ca21dc18b8d670bae1f9a11dcb11171e1804382882304753a7e1d18601142a394c5088ebd123601142ec907921721b2444f84bb0cfe254c3138f67018a3a7a11dcbab1422246c1d190711ad62b5c54d8a57142a394c67b88f9141e0d1c5c185f50c6225dc31780fb01fe12b48b28081062e409c103823b04dd45965d583a302322b5c54d8a57142a394c508891b1f8a3f0c34186cf1ace046c8b28876a2d7110c87cc3eb13c123665d7865f0c0231845088ddf068e0bcc5888a5715362b5c87c916916a621a45d5844f072a41641c483871742090446c903390462e0a46cca1112360e548389169142a394c5098e91020e3744819916b0f6a23628c8c61f224e12ec6de8b98a2d30e7c0bd50d38bb237b40c386cea067434c8b48f538b1640ca6e8ca151ca6284448d834707ea3d4c6e88366a1f32c448c8905921f146466308b11074628446ef83471706463e2278c00a31b1e2c5d3518b82a2199a8c4c6670afa19aa8c3c0450a5946160df867aa307076446cc8a111b1460636785830d9545fe2a98762a2fb064405f80eea2f724cc4a151798fc21f9c1638322a04b00e4019902514f545de3528dd30c3e188c33b8675018a064405f8171096a16441b38093010a0fa42b88bcf10ad3d4e1a38f529faf1a045c74e6192de17bc7eb89ad13563b3c471894d0c1619942538e60a2eb1e2c42b4f5387ea3d4a8b5c1d91f861b3a8b2c20706d1455e3c587009ad70d1c1fa8d6aa18f0d1c8634d079a0e0f3a7dccc0f0e25341e14d876485e70bcc7dc8afb1a0e2c7c3428b2918c228445078a151bbe394c8b54d079f720bcc8ab8b1b155628ac57d865f22ca31845088a0f142628546ef8ddb190624cc7488e5322d61a6434d834d089e41246b388cd11fe341c1ce83891f9a44f411e824122df0a7c1ea4d07869a113c8248ae10ca620846838b1ca0930fe442182c1079d341e570844f069a1a6c34c8aab1456359c4668d07103e2c8c122838f020e4122683c34d07220ee41c48b17227a341a824c69914562aac34d8d6711fe23345f0897d11ae113c1a68a6f1076207c5918245070e0e3c1cc913d03b20f441ea86cf107e45d4040904922de176a8bacbbf053e45ce3dc8f32a2e344f477f5049a2e22c9c2ec87b7209145c639d872f16422c8c27d87bb19ad45be3db90d2a2db114c2288bbea2d7320c4228841192a0fe41fd916b10422c74227834d073a30028b5caab1456208458e881f069a113c5918245071e041c8b4c6cb0d9207642c28ffa93f31dec4fc504f869a413a8b3c44322bd45967dc8b28a2c721742288453108a210436490ed07f2161445451598ca2449a8abcafb22b20e7459491590d2a2aac5158afb073231845088a0f142a3b3c67b8c831ca6211442083f907f6208458e85ed22ad45862c785e4a2b3113c7a09158a2bf0fc48aec1d708e5456657d8b29089e1a545558a6f1456211442083f907f6456442e8a11142a3b3c6ef8e530d961b242c28d67069a) (ReplayFast.packedGroup 6 0x1d943b182a917c509a61d2916684cb21ac58b8a0f1906325434a8b1b0d3219fc1f888432232285c4488a111bb63b0c2218aab1456409c3278b210c3e1dec25d8be104d2207c59186d318aa1c3c131826508e109a62218aab14de207c59187b90f7631545df81cf08e609a423a51b7a36244646b386990eea210288cc69b09a30fec422421985e63f0c41e887108ca054c593919d15f608642ec844f10ba28445078a13142a3af464189331d22394c8d891190fce1f845158aab0eea1dbc26883170bb229bc8698ded0d9e2f8441f9131034e3bfa8a8c5d91bda174c367869b22a113462ec8045217237b429784a10d361a542688953113d46d618e87e8a36726b475d85d31acd46c61fc911d8eee210a10ccaab14de28ac227885d1422284c76188f91bbe376c748911d20be0d3440f8b23047e091470187130e1e3f341c784ad073a208458e8107020a1404441887911d6225c5df821900920c5c13851af99ee3b3c489811b1b39380e668876f1c06309a81cca11142a3b3c67b8e531b3a40e448951ad9c3a21028d5c3f91085468e13a827305860c9a7e1c15305e62cac8ce886710ca2c9c57d8b170732110c42e8a171122284c7488afb06422aac5378a2b08e211dc1f783ed039e3f0c2ec8d8f0fce1db43d787b70f621ed45928b23177e1d945f08a0d0ee22c8439486fa9f87110c42e8a1711222bec1908477039e11c41f683ef2352284c7488a1111f22aac5378a2b1632468c3f385d71f862f8444b8049048209d28d1caab14de28ac3db87b523462efc7878b2117c21dc43f451a9874a075c23b51a7848a3f328d2c7730fc508fe36d823f0e1d468e3d787b1164a2c8c11dc78b0e5608ec3b251a18c3e467e25a859109d146760a98b28a33719dc8be8626a333110c8ae51979c3a1b328cad13b1c910c565f081cf062a2efa8c9c67f0c45464644c889e94d729ac295518b8bae16243f051858bde182a8b4c14f07a545362799070a26f07540c586caa1ff190c30f4c0b840a302a87ec6470c453fb63528622989f07e414f4a2792360d9a0bdc7750fc1054e0a98c4f02f643fc58142079fda27f20bdcc4f02a6081c179844f229a289c587885d10d62bfc300817aa18f164433d4a27a29a21745838a27154e0fdc1a38a11141e246c64189331c923d9442183d1079e412433f86990eda1dbc0a7829b113e22144518b0d11d2234c48387650cee19ec2e090c702b2000c057821706d5431e0d2807d0d8a0a7c74081ed226d42b637d87010e82139a66eccdd1c91429666e8366989f054c227914d10ba283c6418c4e9d5f1ee427c8eaf19d5427e2718624a0e317dc317505f863a1ddc3f1505999ee18da7f0ce491c3a1b22627c395189d3c3e0508fc29df7228c1088c5193a21df2535cd1f12c1054e10382f302a62c4c6288a6b16053a7e1d090c694d7219c57f83eb088629ac513834710ba283c499894d079e0a6c74f8b070bde1a043328553161a1da43c590ad16113a7e57f8a6b144e2a9c32f8393068e0fac221885d141e24cc1e78a171122284448d89890b1a0afc77d4c518c02054c17982071626219c57f844310ba28445078a17123622448b58e9f160e0d1c1f5844312660f440aa8151079e0e4c6f2898906ce0bbc0f882bf18a13a7e300865f02f70e4c0bd4153840e0bcc74f815320bd398607b891291b317b431748818f621f820a9c86710ca220446c815308860fac1cf832108e2332e652894082a70d1c5a28b49146629dc2f786811cc228445078a151d9e238c4a68e531abe3f1433286671bda154c0aa81531686332c5a78b4b0f161d0411d87689cc31a0453b8ab3068e217442c845308a2427c3da8e61177d23661a38b73171a2d447f085ef0d02110c1f58a0f1fa624cc4a68b97079e199414d8ba50aa61e2c3b448818cbe23646308a11141e285c4998891110245dc5a2844f072a29dc5598a33142a394c5098e91141e24cc508891b068e41c486290a51e1e2d0c2ec8ded0d9e1f9c3f0867f21560c5c3b6913110ae069c1f483d09e1f284448d90c520e229dc5598a33068e149482c8b4d10462d1c2f690fd1e1d408e25685049103246c1a38b7316a2110c1f5839f0b1a11c44c483d1079e41c418a88809ea720845a348d9868e0e8c7a98c611422285450b891b1ca622446b5916b11b22d12739c5d90fcd236606983a31236313453b8ab31d9e0da446c821116960d9c1f48e731abe19fc8ba8b4e9ea72dcc5a88443218d3a7e1038f531d3e417a7fdc94b13513a7e300820705e6219c4328e9f204628445078a17123622447fd916922ef110c81ec3eb207945a6433905920d542de36988e29ff724cc1a38b5108860fac1cf847308e20d9c4c483d1079e41c40ea8315015e3fea811c2f3040e219c1e28f9c9fc325245a84e9f85e6081c43288670232318450b889122d62ad45a8804f214a285c448916b16922d4455983a31422246c8388d6b068e31347f08e9f16853f8650b889122d6283c1d183470c9e3f8439a8741216e2d327f0ca17112245ac5a88a131d2228447618a0f07460d1c811876d1fc22d3467090b7969608443698e0ca0471f842e585510976138c85b4fe1942e22448b58b4907460d1c508891b189a18046708b4b042226241f48857104619fc5a38fe120454596367907922a3073445450338b6e179a7a9c207068e)) (q (ReplayFast.packedGroup 6 0x1de485a858710814476203911ca483115c07e8388a29300bc0159282a0f72174518c6670876053c1f0493d881a221449e42f385e62882279c4f317812886007800d001627a2179c00b001a003c83d89eb1462219c94c89b505e628841cb924113e245244f7924f8c8a3b728a4c397089e0d3450f8a1b003e1a042f78d5f18d2261462e8bd11296238443183890cca07bc7b080fd01f24522510c2f314620d3451290e1253a17d432a924e85e7002c006800f20f627ac94c89b510ce28c41a68a211332389451e82f3072e0e5451290e114524a742f68f4f249d0bce005800d001e41ec4f58867144226647128a3d253226d4518834d25560bcc0698a2521c219542f6924f947200bc007800d001600b440f882d0dfe269c52484fb21a31b4c6e44a51805e003c006800b005a2154429867f14a2207c37f924f134d29468688a50a5570034005800f20f627ac433929d13664aa4920ca31089e0d34920529d805600a400583b9104205340a481dd022d0bce433800d0016003c94c89b5069a4aac51290e10caa17b451c82f3124a318c65e860f195a0d9a179c3b910ce4a64227834d005200b41c4838701ee08e494e92ad091a0a3c17952ad8bda219c42a867f1b3a261468f8d5d21b54aae433800d0016003c94c89b5089e0d34956836707d2215433f92af1abe4aac4c252af801e003400585ed25514ab6006800b001e113c1a6891725572f441c48101255320844f852978d3a210283dca31089e003c006800b252e26d4939907aa54f208452c5297801e0034005929713d14a961bc847b06f54a8e496838aa32b07248ca52a1820e18c2205c885127a102a94fc16d0ced4a7601580290772050a94bc02b005a4a5a94dc41507bd4a66015802d084a0dea94bc3ad06f14a5620783dea5270c0c19f458d88821632948c45310b94a3e75487e6a51b11dc0c284708b0716042c18da2830f06342398187030636720c6c18d03123672945c7af10c1117e0e4845ea5130c647b087e2a50f1d7c1f1527b943e286c00f82f91d7649ec365528585621d92941c6a50c4d4a062248386a4ff320c37088408c07205c50f8a1b003e1a7434f86030dce1bac3bd82091af51b8663189770dc2182a93ec3690dca185293dc1ab115149d6014802d24e949e60e281bf07c549de07b81c9028549d619d8298a4e719fc6e98695147949c684c88e7042949be36a86d710ed33d61088cf506d1473e10884c918520da440b91cea4db024c28e526b8daa1b5c5ea52699d22363a544ca8906cd499e5018842a4cb0c8453252638e6a2932930c4fb11ca24246b94d9f8bda034c6cf8daca4bf0ecc512525d829a05240da81e2a4b717b46e752598f0a1d8a819cccd1bd901b6017802900da15348198550a4af075c4c38d60a4ab25dc929c9931b5943462f6800f001a002c6e384c9149a182c3978c6321a20072928c4c90422222a927cdc7149149365018cf71f75492e4e589091f7541fe38880ff20fd319e633860aa493132c2618bd4a48f23844fe524583921b2a921c5bf0cf54906510800f001a002c0808389125624246d689130bea27bc7128998a47f06e40f148498ef6100c424523d8f1e1e3403a523b848a1b641c5810510f948e61d9923781d60dda72dc6331cb61c4291ac7470aa148ce27f8501178148c6215842d00e930ae4298851085610b46154beb90a6214437d81a117d548be71286a510aa214420e841f0b3e01d2916c43b07c148ae2f79066a453059c33d52278d2a368a912c4b30a45488e4bb8924a44306541f2521f85aa0f925facbf5124948761f083e705a610e290dc3e105a60f9a90cc3f114153da61f083e5060e3da290bc22b0df54856200839f0422484275cc449068a3ae45e3521393722772908cec312361ba4907c81906c948366a78e311b51482e2bd84cca397472c373520984561e3c3c6837506f2067403a52078dae0d244714bd384162f4a902c4070ef6210a901c6d7069225da701c7b110b21ec4369876f1422283c5098ec31bb6320c7488c270dce338c6688e031082210c8e387e3059207ac2c382e9031a2f84451890f11d60c8c5e38214a403208456b51ff8756340a089c1bb022547f61c482f5071547ee2fb84f30c6547e6063834b06cd3266311862503423262611cfbd184547de3a2804d0a9947d626f90fea3e7004c00a803c92db13944b651f18f2a21428f7c785174d47b62f78666a3d70ce44084e6d8f6a13dc73651e983de085a8f3cc7313f944a6011802106fe31348948a22a3cb0b6419f51e38ede1f82628c8a318a147864fe894b0cc9477e49b8a08a3bb31bc4724d55874235528edc5ed16054766170842ea3af14d425984e8a3ab12dc2de851aa3a7376c67b91baa3a30ee457951cf98ce18428e6c8590f622e728e5cc0311bd47261088272a38f028404f87e6a38b11448e1c7b710b532363cf8c8ca1ef43dc1088ac6a383131429551bf807200d431951bd914e2254024519d84ee09cc1748326a227018c4c04bdd97ba359a7e1c4cb0ee242d25f1c39f16a509965348b8684330bcc0a98fc3233a08644358b1708860fc457d885d1422283c50b8cf71bb6320c4488c9510861a54342876d16362c7c1328b1904d22f8c40f8b23222646ee27d91b98e1a205c3174be395c219fc329862301d2037c30f8aad145a1ebc5928bb9136a) (ReplayFast.packedGroup 6 0x2c01f8983179e10b43c2801d0f221e4c3c5876d0116023401d92b908c227b41a08449128e0ddc1ba81910462328414b899d0e6e1d344d389d724d31ec42ec8ef6928f002c216801d008200ec04783b3076226cc4cf823106420dec076819f09da215441b85e70a9246a44eb9269128d4aee2f68e6aa57310b44f483ad10ce215495bc19f06ed4ad62268860a567132c2618bd2a5631efc39252a984860bb43874bd59df2229a104c20f04122f52953c5ed0c22084493a84c306d20db440c834b031a1ba443e82cd113d49d6105834906d149ce0808126a4bf034c52051cf8e9220ea66eccdd186d31b63e59284948313246368a40a2bb0ff4109836ca1b713ec4ca4edd8636083c1374c2d9c06007252cca0319ee244a528c499092a20144364a418422473c40c8c28947b12fc36a86ea879719fc1e54a39889a22a251ac5f50c6128b62f68632944b19d4510c5c70ec524460d5885c8fbf320c4a1406b85ea01aa360c1f303d60d92035c2e908e100be1a885f312ed00b64788910805702b45ea401f897a2f52007c7df08f1003641883788017002c006800f003e28b4035834d133a28844f586c1005e28d4015802d08920de41bd927307d22114504889108e629640eb925e944300ac0168a1f88360dea035c02f146a112403586c1803e28b41c886c080d7007c516802f146a00ac007800d001600b450f8ddf128a01aa50fc00f001a002c4f48387003e28b4015800f001a002c01683790762267c12290da94371a2c422406b94b20de41bd83b307d245744d940298bde1a2c307401f805e28d4224801f005201ac50b889124e901ae0178d25146900a601792af1469007e9538a41005e28d42248a51144a0d141c98a1f143600ac014801f144229643298655147a28e42f6806b124a24ac6ef8c63197a242472989451422061c4898fd9212e49ec43080f7020e2f840a18bbf039230b2035c34514a228940178a3514424aa4224839300d600ac014838901ee050c0e481e303664ac450b88911db94ac6017806b144200ac5288a2500520d149538a41146a0e4c224838901ee050c0f181b3039204141c3909b14b2194c51e85ed0caa28e49548a1f1436003c006801f00163184430899d1ec20f8476e83e9128a246c67b83651fb218bc0f584f2a55f377c956ca111a494aa695681b714a22894014802b03824aa2956c02f254e2944512806b005600a400581e3022e4aa60a28143144320c4510529d864239ca93aca51144a0d140178a35072601ac0158029071203dc93a8144a0df0ff4837527b87fa0d941618470915f22bc1fe82a0a4eb07240f181b703663b72931c6951c913b760178a350726003c006800b08e635a41f48edca49f191c31251fb8c7615228a4d191008d3f6e1228fdaa23f0c3c23050e1880211241a283931422285c865c91b1bbe22441b2838704c6430e2008470a1370d141c98447020e0e227fcc3ff21853f6627b862e9ad30e4c21e8d689dbb0f844ce4dd38292053467ac1b5022d2fee261887c94a3003c006800b13d200bc51a844914a10bce20080d30d2a0bca528c02f146a002c006800f14a227ac20081d7068a0e4c865847313de25149278ddf18022902528c00f001a002c954802f146a0d14007800d001629444f79149133217d47354a51820200bc51a898d83ae0e4c0698127118a347c489460381a626346b043cb9ff21b9a179c3671236280c6ab406d8bde2fea017c2f300160034007806d13d6105452c886710aa00b479189b5005e00ac1e5929d1366189433f800f001a002c3018a3c87970f2c8704a3181a633d21e5c41510ce215433f800d0016003c0168f23136a0f2c51286530caa28f45288a3887970d14007800d00160e5c0808db713de45244cc85f50c62264c4cd892d07122534518406d801a002c00782f314b201b44f783cb1ba529364c98cf7190625345088a49908a0fa483d43cb801a002c007802d1e4626d476e865313660e5c3228a410202193c51c83450cfe20b41e5899f149226b45018a110ba643b4422885d10b2101c93d4a49808a040450f8a1b003e231c6ef8ebd19ee04a4920838b23fa447c31891fb016608f45e043cb8052003c006800b005a0edc93a8295003a08e41e58dec9453091427d8f5c80db0034005800f005a0bcc52c8f23136a01b44d986950c0736dc954406d80da2924006800b001e00b41798a591e4626d41a284651436007c08c86950c0619543268a39148217b480a8ef910ba1154514898513523f643074a29805e00b468f8d5d21362932301d29d14b10f2e1c58bd1135101b6006800b001e00b41798a591e4626d41a283cb137e27046018c6f12422814301899f072a08441b480d3144a01b451c84c90d2a368c9544603801e003400583b724ea00743b78a5487970034005800f005a0bcc52c8f23136a180c51283b900da28e426483cb145249d400e876f0dce205c34a8ecc879713241a28a1f1436007c1ca82111852473c85a86d70daa035406683ca80db0ee4007800d00161954955801d00da380c93152ab90d61d1c41d4603801a002c007802d05e6296479189b50c06436a94cca0314ab1a5442046039c0629543018a29076e49d63a492748c071b4c0698397068a08441228d2706d21dec3bc891d122e247c48d8c0f17a22384729870f070e180c3dc927aa507))) (q (q (ReplayFast.packedGroup 6 0x119405480a713074e744078811104e21ba3d5cadd0dbe019c03487ad0f562b646058aa90eda38d45568449273a021404380892736406423284610dbe02a40538069023e260c409872f0e8e2b3455c86d3267e2af46cb84e9273f20b430f4e35873208441a284011c6a2f1a4c1c085010e02243b6939b2032260c9cf8d5b10854e7e1f483f11e562ac29cec7af0f7e216c5668a1127231b4c9c7c2451e01260e3b68d971056260a6cbc11f0ada19d44108e3c9307019c118898314e229b41ba8abd104203141f48d971581302e05480a70146021c9c88ad5271e1ebc56c87491026203c432876d15ba302c55683b1052e4e6440f825ea7371a147204c0b8892302c5018bc6a733029c051829903fa0a5a9cbc299052e07f411a5395810a01949ca8017056605c29cac08700ce260c0b782b4a71f2b64224938f10b54e4e3c28850a71f4e4456a938f1421302e6ef891b023e029c0518393068a4b7c9c9939504722af4560829318163a029cac0a701460e4c1a292df180208e455283bb052d4e4e6ef891b014e028c1c9834525be08e41498297040a0eec6fa8aa4a71f1d2440f8acd0da6207c56688211582376c67b80a9014e028c8dd870d0e1e2ae42788239271d4e4622480a9014e028c9c68ad91042207c5608acd10c2284467b8ddb237633646688ab909e208e43a6938f8a9e20c414b538d8f622b349c5c81f15b11f76224899b19ee22444d68a110fb94e2667b92aca70f075c65289a90d9d4e166008dcb1f754e0e062836701d62ab29c0ce4f1549474e8e98a10a6ff10046d54a8d89ba2a329bec01702e14dee42e81b10c6122264448992a6f310149bbc69f10894dd634e84c50c154cd64109334a6e743846925371814a028c032814d029602f40794e478bda029405183b31c8e052a838c31920e14dbe33288410aa61db43b14ed79dae2b229b6d27f099d4dae27d907f12c1441e22191069d273a4c3a08ab8a6d303fc3184ca99a3e31746545367844a0dea749c7291d254d9669293639422283c7678c8326c34cbc3054c81897632029afccdb00514d761028272a6b70fc44215359880611c29abc44918014d562b68674801f003c3675353839a1b2a3edc76d0fb6215c1f48470997f1a9465f535182de0f929a7c77910814d3612f828ea227444c2ed534b92fa176a99ec76f26794d2634588409d2f17b474b534787d20db29a2c7df08e54d0e0eb8e58a68305bc33d52138bb213243f092130dcd4cfe34a84c9267b1b9c6018a0510814cee05380a30472091455483b70e920a5a99cc5f5266f3fc442e5335814a028c042932ca38711548e1533398ba329a46ec4550f6e0c5c12088dca66312ec37c532f897632044204ced99da2b42996c14b029a02f408b532b81d6188a994c6eb10320da2993c54f244a1542992cadd1c062b52991c78d09b61d8c2e284b8a6430cec406531f88522f3a98ec41b07bd2a0640d8a80a2f7067c69f801901e1299621e834d14ca45ec1e7531b85661da2989c37906ea0674989531986ea4c5e20b841900e94c561bc83750df61bfc0ce859f26270b8403a531185620f7c187876485d70bac8e1530f908221143ba83fb1acd4c361f083e703420b4c03a507f985e347c8dc862f0c6a1ee440b85f70bf241fa8dccc2f1a3e46e2985c3b10766013a984c41302ce068a983c659009e152a982c90b14294c0e187846301261f42980c6bd02d619da97fc6450c3d4bf62d081a100e941362fd904ca5f7253433291ed10ba16bc0d780af02fa0be445088ab177e234c43e910b02ae0d4c4bb52f9883a214a97bc85510a2107c66f52f5979e10b442a52f38c4e1bdc1bd52f19d86246c90786eaa5df1de46c441db90d64bbc24c81db00e94bbe4358339092d4bb62e986c90d9617340c288a8a5d721a419d8814a5d3009c01286eea5cf00bc1a7887ca5cb1b8c90752e381ca03b40b95243a48619da970c0d525b633e46ce49b3954a004c00a8011136543461a290d0a5bf0d141c98386a5bb175c34986c8a5b7075434b86caa5b34b541c38389048a040457852d795f62c8c5938b1714162c5296acb7d234e2cca91ec5411a7d41c618f88a898571284838400b801630aa917c00b245d308e0058c22a463002c91851f3801647ca646c00b19194826005923c9edf002c7b7501f8016407a8aec00b24112fae0058bea9933002c64c4cb3801632ca888c00b22214076005901c9a6b002c69a50c1801643027dac00b1f69401600590049a83002c6a04faf80163eba7e3c00b1f8d0236005808c9f0f002c7c34fad80163eb253ac00b14e9022e005808a807b002c01e408f8016023a01fc00b007d010600580409973002c65c49bb801626ea777c00b1ddd1e9600587a499e3002c6784f7180163dc2775c00b1dd5352e0058d4a99bf002c66f4c858016321269cc00b1a7131c60058c709a77002c69d4be980162fa260fc00b183d2fb60058bec80eb002c03a4be580162f925e7c00b179d2f9e0058be6a213034c0eb927522ba04b4884889700954b4e2cf84e8a5a3194407752cf8ca20512966c5910add4b2e16c8340a593064c0b852c785720b8a30cc19f0d66187430c8548a58b0b4415a52bda57a219c4f452c385a20dea95ec425257a214a960c19b03c14afe0ca8172a57b278c39bc73713d14ae60cf894786ee0dec1d882308e6f) (ReplayFast.packedGroup 6 0x386e1c98e1a9c7b2b640348e93014e02a43d58ac90e76203c3d78d97137a2ad2676c7ab159233b40344d2f80d21eac73e8ac8997f112412292de95a3394c6f6406980d234bc6cb8ad1197e2144439881f15aa2b343d880991b2e34bc5688069197e214443985d909763a746fbc4fb0a5646e44b04ad195aa4e340348ad515ba365c55a85d915b2021c042808910b2285472986cf03ae2a947278f4722b64384554406995a2021c04480991a5e01a429284e71d0a2ee26bac1cf1ae9365e6978ad90f562b2405480a71b2e1cec43588149b2f2b4404c8ad91bee01a429284e70112021c9c587d3023e1eac564808910421d945008e3d1b2d37de697809915b2021c0448df710d639da6fbcad90132021c0448df71cef2b447418bb89bef1eac56480a9014e39da530cd2f0df5287634286c8863b318c6d142679bfe19d204cc0990f562b2469786f881331eac5648df715822b6439d87430e522b545548acd09f617645308099143a1ec48dc89a913b6258486986cf0fce1f84297852b062e0c8418e8589008a099c5f087132262303c0d58a1310c134be56887ab15921db43c58d2ea77b18d4621885c9daf005c0774e938f563b5a697c12d15b930c63258550825b2b649de8d2f075a04b456a886b186104b66fb8ac1025a2af42f686950f562b2440f8acd0f623a4c9dfd36310b14ef655a8d5b025a295455e4bbd8d2a2ef2697c12d157a1a546978ad90112021c042915b025a2af434a87ab14c228746fb8ac10bda207c56683451112238c80a93bb8e0e21629dcc2050dfd2a261fb8a88a76f034c1cb8366a7530fc4932406580ca03cc05280a3010a4ea29dac3971be94ea69b893a9028504b63d58ac915b204b47a38aa5010e1d0c9c580a701464ed49ccc2972732097a9dac089010e02146b6915b076e2ad4200844920b935b63d58ac90e86029c0518d6ca76703ac9d8c3af06f135b61158d6ca75f0fdc421538384560ea41ba4f478ca60eec99a488188924b7a096cad9155204b44408db09ca32a046d6425983fa0962440c64515821eac5648ed315724e0c552804509f6394456a85d91e8e2202728c7051ca14eb695189cc9ca31eac564873b0152029c043808910524eb2096c7ab15923b4c55c8aa927062a94096881f159a394456a873b104220ec560886b09f62ad469290b998863eea728c7ab15923b4c55c9383154a011408f85d911023af485c852f0976394497f8ac0910317644ef8880825b20bc5549383025a2b543d58ac91da62ae440f8acd0f623092096c7ab159202a40538087011204b455a886b103e4eb640a88130f061f52096c39115521eac5648ed315722a9402281d7025634a4462412b823e04b409580c502023a045605383823e1eac5648087010a0224727865322b64eb456a873b1b162ad45e38401073e280c48d8623068a4e0a6c5c86b1b154eb60448087010a393c8ad86530f562b247698ab90bb24eb455a83b926694eb64e489dd19062f1a99fc6d3267d4eae2f68ecca753193408b53a783fe08c2661ccc30a914e961598764a7471944311489d98c626e444e53a1875e19440758f809e43011c0668f20a73b14047dd5395958217b4278862f15814c963b788409f370d141c54f85929a1992758c4c90d2a4cf26dfc4031085365e9ca86769b271b5c0f586e89b1b03141f4837685eb1eec42d82f518151eae3d58ad898fb0eac91b47ab903e1eaa618c0a7014a021c0428dbe955b31f41c547ab9b1a2ae46188abd0f562ad45668d9710422b0427d8aad0ca6364c5524dbf893a36fc24f4d93814e02940438085011220c424e849f1b263eec21d840f1336456c4968e0f868a3e12556cd8d15721b7c3d58ab518622af46cb8821158213ec04480850d8a1b4c08f80a7014a021c034861f09d212d433a90190bea43446e48aad069a0eb4558840f093d37ce00c80ee9b2f1eac55a886710d64c926c6cc31157a1eac55a881f159a365c56a8e030f622b744338d8d10422b343278e0f1d6a37ca6cbc8211d61227644e860a986336c43d58ab5010e02140448d971f362b74482915b273a0e441db83b915522a941228345042230c29cec7ab156a3e6c56e8867014e029499dc49f082a364a7cdcd970f562ad404380850112380c34a8ad510d63e6c1c883ad076e0ee48ad8aa9154a0d14108933b186337d46188c0a9f37029c052849d093e10ec731c3e91c8f389c42d4d978da61eac55a80a9014e1ebc3d88d9715aa2b74435881110261db43a3933f157122262f68695111218ba703c2c7059a11e2605c6d30e1d1f6e11b82028f57302c55487db1baa2b343d58ad89bf71dcc6b34dd58892358e36982451d6a1c3a3d5c7ab1cc62b543ed84491ac631cc4a04d6398162aa419087db0f56358c1cc844908e20fa442b876d1f351f6e3d58ad91b2e1f6c5664d978f622b544328dd48fb71eac6058aa9073234945088ad9142e22445098e9119ee3b0c3d78d630892298404c8a1d1c0e2b5419087b50f6e1f6c8d4928d08ee11c44e48d8f154a073c2eb8f0f1572229c16483fd1bf619544a78f03155a391c56049838f0a215a3d5cc0b1552112423280a9014e2b743d58d970ede2b544c18ad09b2f2b4456e8c0b15520e642248d9715aa34941908a0f1426285c6418e91112221044e486c708ed3e6e7cd8da89b2f302c55487ab0892)) (q (ReplayFast.packedGroup 6 0x23f44908c0b0e220e1c1c592a904de0d941b485b103620b142338189114e24e29f3c019002e13b40398234a7cb21846ee8c0a9d6b1ec475a8cd0a7c71a8c33d53e18ed21d8c18482b4a34b0c7c8d253df80ca004c0088015133922e645c88bea7bb0c1c15a53db80ca1aa435592311edd4bd603292f510a14f66032886720394f5e50889ad10b21a5477c8ceb0f761b2475d884510822efc2c182cd17c14f5603287951e0a2faa9e8c3b7239e2c9c40f8b230f62208458e93d116321d3441d886710b22cac7018b21224e026458d512780ca138c89386f90dfe2a742d082df00e94f468e78b2709f61ec49e8870d239e2c9c9e9cc0f142638da9e8d1cf164e4f3e40b8e6ea39f0edc43591cea79b16f425b856ea797006c2b482b69feb06ec7fa53c9838a4f0a9e3c16707c94f163a58ceca78706f433b5289999a2172473c8ed11cd27d66b3889f114e23a44fa9288a7832b044bb53998472302a088c11101154e560e080c2a71b1a546e385ed1422283c50a8ecf19ee320c7298da31b3a18bc42088450d92132c0c485010ef6444a9c5c813101a172c3b691ada35a1b229c0c3bb1f0145862da9160a6e3283c5e55357889e0d341c7533b84322c5299ace03164d4c8e167833ca5cf15e42ed52d7816e055a962c76d1aa14ace0be8a5ea467094c14a521592ee482e5078862a3e70b741ef5183a6b644c6644894893b331744a5885d10b2199417c85af13b1440e2598d3c9bf313ec6fc50c18bda3542850c34d1629360e1c98d82a10f17b4837d2471081403e59b821115f9401e58b8b1507e24b5a7fbc06f0d713fd606081709fbb2c5c5708b151f570e6c8b34e8d89923a327a3c065002247ca769c6d30dcd3ae608680f302992f5e2f8820b17ad3a76742867d0cea0654749c5990d713a162da858f0bcd39f6219867d0cea06542ce86b89cf3072479f4d9583ae261c6af48af81a60e846ca41e583c607940cb804d0291111e1c983450bda1b4c868881d12ee39dc28084ff1242264c21e8445088e244c4558083020a304c43e8907041622bc1b24e778bda372440e850109fe24b47324a6b8bda13ec26485d914d635725facbf51801393e0328013002a00444f54e3d8a4636c62a6854f0b2e13b26cfce9f15f135b625d854c9a5f013414c4ced809a0a5a673c30d01090bce1798aea810b01940424cc98dfa2102627d2151615312e40b900695bb17b47fa4ad984c20862518c3a314612b562328f9c82a70d5c0a94ab187364d5a3e7c34515611f36032819100e91ad63e680950f9d1ac635880710d692b262fa900e9137408444d4ac190324b9a104c02504112af601292b2957300e4919455b8ab64c8a55ac3931d712ac61cb8d9e955302748c14aa59496421a179c3a105e529861cf906e92db1e5c4b6490589523fda3d5c4af1fb904b62e38faa824f128c905411f8582313a089c305220502a60ff92c4814f030408940a580ca004c0088015134d028e0328013002200544f6408981be030a043c0651991021600990c080d32ddc4898b8480cb01a455c87ab159234bc56c87ab159201941028a6080cb01943d58ac901462b740448087010a02a48ad806915723b4c55e83450726029455280d303ae37d448f88c9024e040474e40a58f562b240348ab91da602a432a937107762aa46d887ab159239e456a80650642022404380850152456c1a28393048a09bc47a8bd12501028e0328089010e0214054915b0f562b2409684010eda241437d8abd040a1a546738e1a80cb022404380850152456c03280a3072e2a92051c065072201a455c8ad90caa4cd2032c089010e0214054915b0f562b240348ab915b23b4c55e8741156a01941dc8aa5068a034c0518add025a1a543b686fb0df2081425d90a11be9028e56c8ab50146047c4338067156202a410c4067882a2152032c0a315b22ad405380a500ca2b74433933a80cb022404380850152456c1a287ab159201a455c882115823b4c55e874100ce04b4676876d131e1bec4908205045e37d400b80651549028e56c8ab5076e207c3d58ac900d22ae43a280a70146021c9cc490580d22ae43d58ce115911f76271862681532b643d58ac900d22ae43a0882115821f7455a890515ba33b44c28d1f01511f766b68aa907321f72054c7ab159201a455c8ed3157a208456085ed0e8202a4051862f09e2312a3eecad9103e1eac564806915722b643ee8ab510422b044828add0e8233b44c28d1f1da62af4096876d0df217b405480a301124894625cc4b0a9d365e2278fcc8fbb2b644108ad90f562b240348ab91da62af46928a111b2e33dc76780a901462b049ca8ced0a9e2b7432a8e79154a1f7456a4d9780d22ae43d58ac91a5f1d0456c4ced825a1db40348ab90f562b2437c8ced09c62af23eec10103ae1f744894ced8f562b2409686950eda2b369988da28257005c1128eea81331a542f6936280d32b640348e930f562b2439d86fb040a34bc56e8d97156a021c04280891c7a284448d809922b6100470d409982562af473b8ad91ada2aa40348e931c7a28446ed8ecf014e02a43d58ac90e76203c3d780990976182c67688171bde2b32095cd97156a2b646b68aa9073238f450888c71c9e2a940eb8045025539de6cb8ab515b235b455483991c7a285c44884491a5e2b74096883f0d2a11cc55e81d72701) (q (ReplayFast.packedGroup 6 0x254077924307ba533c37a873f0e4e5352a67c0ef003610ec25d94cf0e8e1cbc27480730b22165c98d94ef040a5104a6ed4db1d865372a77c6750e5e171c98d874924860f6421d94ef29e33c8ca7654ef8e5e1d2404a843b067a204441a837529db217450894eb9d862e54a74d4db29cf1baca72cb2529a7084458654cfa9a6533aa71c48108fe2042a67d4cf0ce953763758b94a9a30cf4437881081df0254a68924307ba207c07786f529af1d0ca6a40efa9a2207c92183d910ae12ec07785bf2636345668a8ba8a39b0ec4a174d15a9b62a845d294d72399120e1d8837481df534468a881f24860f6442b816707ba0f1400d8017097619d42ae856b09d201d441085410a861d3431180ef040a0884a6384831749531e5cd8a9f15b62e8c5898b2b08cf0d1423344839542531c8e640ef812a024c171834308fe120c791932d01dd3456a688095003634543a086f50e521d0c273859129b9538627d8b7ea9bf2e7c27d8b62a9bb19ec1ee94d4a9b738ac5ca54c794223b0ca6354d9812a5352a6bca11297b3b0ca5e54d584ba080aa69c5bf29955346a6594cf8ad62e9aa66c33505c5532e98d8ba6a99331748e654c78dde2e5268ac4bb08663452a62c85710a210544394d15a63619d433d86bb07b2215c5d48b7108763454a61d22716fd53061ba837b075e03c2a5fc92515ee383c5c154bd8dce2e52a5dc53b2973165c27354b782ce06741f254b597860e1aa59c167104219dc35e94b18022450a616cc2d134552be03a85651f5952b63b287871ee24f1e98b93c6a95707040dd83e6a95306ec0608116a94f2e8c3458b88a94b08441cf8272a9470ea41be54a186761ccc14b4bd798522fc430a8bd70c15527e215879d10a539464c989251ca152769218dff0cf5526e352911110a21e2c6468193033a5266921867b1bfe189aa4bc81110160bf4167873f067952566d1860b0bde2de2a49c4d30a96163c25c549180ea523ea229446a4670874919548d8b3a5112a45c35511c152263969487843e3072a42c64728f603ac311859d1dde48c4a41c22706f952060ea81d7229151fe323932aa8fb060c554547b81d6493a815c151205551e6219854aa8ef018c4e98780a8eb0fdc9d791df07a151ce3219126a8e321542148c8ca8df0cbc147546d9d3e2bc2a35c56d0ec5146628c8040a8d300544f1546789764ee2a32c95d113d518e72986cea8c30c04408545f8aa61992474c8e9113d51762b693e0a8b700440205459802a004400989f09b0319fc6c054578b4201d2a2ac19f01e10d0614b829505ae0d02a29ceeb01e201bc118545199063cf22dbc2d7067d146e2db851a999f08b498987008e13143c32042bf83d60bbc15f8708927b333c36648af9b6e04046fa87cf0d2a1a5c34988af042624f2a27c5ed1b91513617f833ea8971684433944b0936125c0cd83b900ea0b5478983e2a897168416d8075032a0f82a24c3b7092e126419a819b00e947062c191c0a88f039c1bb4e139c262172402c8050ff20b8aa22c423084201d2a21c6770cea059c2b2807491cf1004035847106ca49ec1318709849e239c10b402b88921c2436c802aa883284442e543f9bbe238c36c8e64a87b11c46608364a87710747b6542b9a9650aca1cc85310a21ab4918402b88020e4c1a2885b1422283c50b891b1bbe320c44883870712355c5e3927b06ce1b040c5858b005550de212837510a633bc16f85a10f4d50d610f86fea867219c80f5431864246a2a17c21d06e950b642a885128571e6c9184c9394d21b4c64954298eda3642157c2af0025509e1f281bd02e55096342907aa847104c2088074a843215ca0fc41f083a01d2a0ec85510a2107c646541b8ede3cf2708c3751c220deaa0cc399069e08f494054179a9e5056507941392663bfaa08c17300ea06f420e940f854e0f7aa06c7c10f86004298fc0df27450196032931e83b701940ed52fd80ca4bf2985c06526154c36032930ca6270194989531980ca4c62983c065260d4bde03292f6a62b019498a400b80ca002a917c065245d48c60329230991b0194646520980ca48227b7c0651edd407e032901ea2bb01948ae4beb80ca2faa64cc065193132ce0328cb2a223019488850cf80ca433a712c0651c494076032901c9a6b019469a4fb580ca3ed2802c065200935060328d409f5f01947d74fc780ca3f1a7d6c0651f59004e032801280230194008401580ca00524ddc06513753bbe0328eee8f4b01943d24cf180ca33c27b8c0651ee1375e0328dd69a9701946a54cdf80ca337a642c065190934e60328d3898e301946384d3b80ca34ea5f4c06517d1307e0328c1e809f0194027405180ca014203ac06500e92f960328be4979f01945e74be780ca2f9aa05c2cd08154afe1f283df037a4afaa04c2cd06c9501e3c28766a80b019435386a300e9500e0cc9236984703ac611540185ba08d29ffc3a123f14ff6032923110a60b7c1bd514380ca00548a153fb90f22f841a48a60a7f3019477787a8a7ef019411592170dfe167c98953f588922d429f9cc2f17a235fc40c838aa62f019498b4c2380ca48dc1bc8c2327e30b749f7c1a108694fb617082df06f94fae07383ab06ed44de364913722254fa60328bcf0ec9451e0328015228d3dce0ca8ff4927307147b94467872a091436982110dd626dc4e08c2f17a2) (ReplayFast.packedGroup 6 0x99aac9c821174d5646a228376ab1f547cabf8ba8a8c30c3ca30426784ce56242315577a33e55dc274426781de02546ff957704cd54368638ba8a3d721ac8f5426781de099c04a8dff0122167435386a509d22e9c3a3874d0e6a20bc33e817114e254345d4558d8c823fd433e4a85802a004c542558b803212d4aba5589812606f46ff867cab0f536c5cc8baf267a2eaa133c0ef086634f400c82670cfa56160e28ba7104254243625583937e31bcac0cb751b462e0aabfcf41108155ee69e84332aef0064abac2670cf952ce5d4951f218f536c4208e01a97a280a133c195037a05c2077c0ef04ce55d486386f52a2e380426e93c909ca55dcab4808f2ae21cec39487d30eca0aac03a94b30d8955dea8b8c05288619dc04782ab07b21d9417187f527871c5c3e94e0184ce431ca8b957501de4f0c0e295691c021d0426b89e89c034f0c0e28267218e545c07795590ec6171c00a8e012ae14f0e13390c72a2e1bd4aba80ef26aa301433a93c3011e15948569142aab74c5c1bd50c7aaea556c42b841d083e0f648638074aab755dc9e495752af6556cab4826701de55fc26a89a3011e27acac087470e6a007470180a4ab03023c8a1557fa33e19ec1ee8768aafb2c3c5a890e1164d55ee9e4957504ce03bc9aa8c05288619d4155919f0eca02340479579228555deaba826701de10cca8993410cea55dc3b185c7002a13ac04789e92af31d1c39a87d2aaef0c3c5dc808caaeb4f241339573aa2e118aab8c01113d1380639d8e0092ab25540085551aab25544273556f8cea19dc8cf950b2a05556ea8b8266aa5f2e645d7952f1741554603993e09c7f0c3c3b1426781de099caad8e3f09ba5274a34c16f13c538fe07782670dea556caa89469087612ec5d387290e861d0402995592682118479189e3002a55b433d86bb1c7e3c1c6528961105e20b40a49186aadb3014ab5d53f0ce9554604a8307060237fc9a0867b011a0f640b384db2aa155a600885bf2681559e9a089e291cf1b044735565973a558e3d88ba4aac3511470a518796c22c345ce8b7f230e2bcaaadc45d28d2099c37a8463012a37fc5d387432ab619eaaafc8452abb1a545b8555baa164a94a7c5475868e51d2aacc591096a139aaabc34516494b5696a8b04aaab51141bd5553967e2ca41a383d0aaa30b8c03a554f9666054c58e554d81c2030a8c3c4fb230d34066808a22aa9353cc5998dad15c551a60498dff2a2511f61a383eb07a1099e077847d2792099ca4e816f07b2059c42b953f0cea552422c9469174e552e25d86c51f0e171c2dc84d900ea207c41391eb1a2951a635d9468aa9311f413380ef293a05bca9f867507b2215c9e48461223e0254180808d09aa1b1441194dd1042551e43788110e9d54fe6ff84b5011d099e23e93c908c6099c9e48463012a1b14a9f8ba6aa8b208c3a75543a01e2c52aa0cde110c533fe1a3893119fd54fe740950b293954ee59b8b4b16122bbc82dd05b1291099e04a8266aa675374408883310dd53c61d78376a9bb14f42cb85e488fb10cca8994dd2a66214423e886708c111f623e953329e25312a9bc23305c554ce21d84bb174e53c440f9532a9e303bc23e94dd174e10cca899511087612ec3a387490e5e13ac277801500e619d42e38231104e2044a78833ca9bb11f4219843b061e1164180867b07b2215ca6e54ed87262d4aa6ed51109765374a9b953aa9bb54fc5d3881f0ea653b442e848314220814a6e553f9022209c5d3447d88fa10cca898462aa7b13eca274a858022278a23eca8508ba34d423e8856aa7321a44084a85812210cc33d8a85087612eca9c953b974e1cd4a90550b817e542aa9cc091150a54de3a38ba6aa6b0304053950b029954cea6d885d1422283c7618c8317522a84a7755319542210aa97ce0317552a1627584ef00322a12a88c53d0b2e13ba3edc07100e610d2077c0ef2792004ca88952b2a2e1f6aa95c6f52a451f6ea8880ef0fb64f24009949d07b2215c0b3845906020c1c187843b09762e9c40f952b29db536ca76874917522a8442e8a11141e3b0c64186e7108654b65a58401164154ae40f801b104e549c8e6875309be01d4a94c22105c5549e3a388110b2e13a2a88c0ef2792004c18380872a221bd41015525973e2c3c5b18af514522e0282dd05b04d15446a8b80910fb6006c00b949d02e2542c038950309d11f6e077801b2a221f6c37a9523002605b40e286791bfe159415984e70eca1cac39e87d2aa470c2ca8ec2ad04051f6ea8880ef003610ec25d84ed086613ac039931b0cea07140098087055a5474a65874d0e8e548467987daaa43536c5ca885d14223b0c373951f95422ea2a8ec735174d546e5ca8ba9173a54567018ba4aa2303bca8a86f52a2237fca8b8013038a545c9e18012aa33086459f5517861e0c1c3b25511aa2254640e29516aa3319e40b095178026021c1838202aa2b006c276843300e25446a889513838a06f433c5511802e05c433d550faa0a543610c8b371672380c59e550b832205c2077c09301de542604a8462aa0f1d0ca7c550584322d02a81c5410c4554061a38cfea9ff05240a5819701e543e659c8b4d164643e457854fd967a2d445938e9f15e953ee5b985ed170153e610c8b3aa9ef17b45bf54f598e2215aa79cb330bda2cc2a77c6e71082533e34a8b6c81df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42241e755d787ee0f4aae1c6232b7e15acae195d1855e1d92ae4c0950d8954ce5d395330b3a34f430e940509d249b429e87312ba20244ae495d70ce21d84a8c95d90116030c536810b0785576611094d4abaf574c045816b0cfa57560e180c2aba70aa43b455c990de5722ae8c86f2b921f0ca0687c12b9f004c4f455c995222042a99cba72b9249b43a5807100e61644275950d0cf656fc1068f9f002e50343b382b50c4602541989532ab9b05840b595b1ab6201d2ae4cba72b7a1cc429a85412b8a083421986232b92572e35e8824ab9319dc0c88ff52b3d57165d395c50f8650343e09142ab8b2e9cade85412b8e137c31195bf0ad65712ae3c4330ec557163b282af2b87570415294b0ab8301d415a80e3011956fe33a957d0cf556f68cf87550f7e1d8aaddc6772ade1f3405f95b18aaa022aac4cb85174635745b350a1868a4282abec1bf2a15249e493885c99eb113c5a04a71829a29c467a8148aa57113c59d5521966e110c5a5550da33e13a4863c59d0ce938a65a0844316a9249e59d8443169d201e3528d3c84cf00440b842338cea55bc0498dfe81df12ec077859d04ce249c86384b51c7e562411986f509ae137439d87432a1a01bc40384611e621ae2403c67f0876201c1f4841d1c522ea2a86c67f08762fa403a8167033e19f4aad885d1422283c7678c8317522c946ab950d08b2005435d94c3a9862dc2a86ca151ca655f41eccded168508ce13390c71c7e249c077867f0976548435282332a3e207ca86423384ce249c86380ef2a42501430e8e3f2b12006c3a4952b08c210441ec82332a970eb41bb43d981de5484a028267124e431c71f9589096a12cca95846110421a94353801b0032552c1ec552b904e56c2a90c267218e38fc49380ef0b3a12ec27787470e6a548433f94b31d131074744552188762fa4a9050c7924e099c077859d28c2431ca9586f50e5242b4ad49404aa57431c077859d124e518413384ed09d2501439a95a8a18f03bc2ce892728c2099c33f843b218e1bd43a18741215a1874a0295892ab654ac23084112b7619c459283e5054e21744f18a11142a030c6ef8e5301ee0d141c48395160237b458755bb88761ca44178827280a118420887410bd619fcadd95bd0cde0f94167849f039232944d48dcd0d9956f635a85c91b3256be00989e2aa57099c49380ef0b3a431c37a90ad0c3a54acad755bb9042147a863c0ef0b3a249ca3082670cfe12ec27684e90c3a1a943a687352b76431a700d4db1c0156ee98b882f06ed431ea8f83c5218e531aa30c73b0e8e13a2403c30706020b8a1ecc67d07ba0f64171880728c156e633e95b7832a1ae2493c267124e2e9c71fc4b50ed2545c5dc83dd0cfa071471f55b5a80a563e5d3953785561da2a30c80505c651843fa94bf8b920052493c26701de1674a5f9405124e49b4a9b872d2b522e9aa95c26701de167404a952b011a05bc061863d1b3154de07794bf0b3a249c9368267097613a439c86a5280a19fcad494b2a4db1cfc3a584e8924f03bca5f940504ce49b4a9b845908b6563c2718757174e3e3c4939570aa6f49b407794bf280a099c2ce958f09c61d5c41195372b5e56ce2309589838a5622ad7c095012254ac3628d990119563e0778267297e501433f86a524da10ec3a8958f2a6f0aac38b8764a4db03bca5f940504ce54dc37a926d08220ce417182ab174d49b607794bf0d4a54dc39384e3247a21bcad888252b5e49b423055b1812a5374a30553781de52fca02861d247a099c2ce91d709d21cc4ad8845908b6104419c95372b662092a9bcba70556249ca9b55b3a80a1044aad8c7d05a20f9433780a7814e1902ad8c0ef0b3a13a4398853d23ae52fc352923d10de518441295af88c207040e28640ab5b2e145958e0f15f152fe077923d04ce34f469f85350e561cf4a5f55ab854e278aad4d51705561d943b495a78ad61f4aad2c08f0fa552fe5d395172b4252fc2b595738ed20f7433e54bfaa2e209432093c383823d1a952cbe9083a4442133c0ef0b3a099c37a93c32a2e55cc91e94bf0e521d0c3a090ad00a6187422e8463038206dc41092a5028a568e10c957595fa2c545978b39166628a45715573803655d409681c5002952fe9e195172ae652faad0c66d0ec6171c3e9523d8c2e48f2a5fd3c304ce545c37a80ef0cfe10ecad084e30c3a185c352940508ba542423181c1036e4a94a8c872d0e7e0cd428e87d310da19043b28b2905a6127c1da94bf190656745d753df84324f7aad0cd3f247a14d439584630382567e3208824a00f401c595559d967e3924594558b85a60deaabac0190ada55d269cc8671a715616819885ca7875614077958b278556067679580ab2f067c0d0837aa787099c37a80ef278618745d3845d254a541aa84c0932a115656599810115c54f0e13386f5278603baabdc203011955de598815316354f0e2ce90ad174d38fe2e3801484cf099c0778e3f278555ce0e28462a787565413380ef2aee55ec30e84d52b3a5014ab98093012207040de959727861552493c2a9124e004aacec7470e622092acdc3f707e22c5aaccc6d32679565e061808aa34f377c59f8b11234e2e82abbc59d2aed565613380ef2b2a38fe0e2866d1c7e118aacac26701de16748eb95950a8219040e09572ab2b1674277919f0d4e185cac64267ab0a) (ReplayFast.packedGroup 6 0x2cfc33f851d16a60cd414683e91a8d3ede5b28df7170534c65d08bab0f622ebc59f86f50e8a546428e8b53288a113c5e58a11234e0e441ba451d992a32246a7428d851a125c1da81e11f6e024c698851d0c8157ae3d88d4e9dcf091477355cf908a570eacd9607162903065d395c30eb21c9c060885110e653d42c887170ec5570e3ac80c110a2215cae795eb0e7e505427295c2abeb252486c8858abd7214442b95cf07d21d5c69d87f11ea21d942c8829b24622cfc5948b5308860d1c8448948ab9f138439e95c398e221caae0c89116762ea45a78b0d04d22bca060c0c1174d55469d78b22aa572cf40a98b26a81b2d0434a8b30a4db2ce47c7c4431699398e62e952a944b070c5124cc598ba249a512c1bb0cf105aeaf4885881831d6437a80c1144a139431e816b198a1d94ae88e630cee18f43628cc50eca18e4ae14cc58f865034ae7416b8eb2289431e84e501821c9c39f86f501de5374662816b2b9a572c33b416b8122097410687f50fe21d840b586770372583c24d4cc58e7e1c9c048825d041a1cf44378cc50f5e1d840b586770d7a29420b5c16b0406022a731d5f91f6a0a941334cc5a92e1d92528c859142233dc6ed8b65174246ec5c14a258eb2030439e95592aa21d8c3b487c1041a0aba060c7590dea3314060872b0e5a3e3c93684e5144a294441187170d8a1d94ae886772bf201d4b0b826694a31d6437a8cc501821cb47c780ef0e5649b42728a2510da1c5c04895cd2be928967089518818333143ac86f501821d5ca0a84e50c7a2892146ca51051a126a512ca251cc6570436255dd81d2188aae0d5f70c720044311830901c6570403a876106060b8a731ca250cee57dc00881651cc52896b0a88248183030431ec56b1449030607787590dea33143a295eb10da1384aee80c10d8a18f4afb8011061219cc061961700ea57ec06d819707822942b0bc2a52c230cb417155f7aaf627a2060c75901822092aeec093012257743e995f5952a126c0dc8676abd71d643a295f481831384b0a85350a821bd433b8641018200f4abdc2af2af528862b58a20a1b343645a852c9abba542a731c075054a0cac1714cc58eb2398c662872b0e5a3e3c93684e52c1d49b6aac820d24d93316731875925925054272944521420fa452b8ad7167e2d945d78ba1175617643d8844f18c23bdc8f38a11141e284c3bb91b71bb624cc74888ff1e660f3c66287e6a82b556427395510ec61da41848071002e57ac04987d2a593398cb0887589cc70fa43ac8e630e5a1c5c3b2829b167e2c445d58b5314cb0c845324e638fb61d6437a8e6309ce10c43ed83e9104a585496480e50c4618e433b814f032610d416987650f5e2cfca0a8bcaa5934b2492195f69cc71d642718e62ac2b024caee86bd0ced584e7c58674ac231d14270960fa88a5462afbd57b055e0b4cafb557b8eca339cabd87d29cc72cfc5d78ba116ea2eac5a984430f621a5473154e1968a2d549138b468a572e745b08dcd29c214aab06c3cf035e0562b05cb7d1b5a2bc27e0cfc116fd0b1e3f382c70fc144561e9911507a15826599956f1c91581e2008b2cac0b31345154f7983263de2b01cc0f1afd0efe1df8142ac0313ec6bf55ff96662d1c21e92d4a987530c5d455fd96de2da46ae8b56abf70384aaa55f980de0594afbc08d056957d65d79219967e2c445d08bab24322d4aab7c69516d149b6aac95510612004a10ac8e904291d663ac880724da55bc049820d1bfe57ce2b295eeabe30934af6c105157157662f69106aadf57b43ac880724da55bc3a795d909be57be42894f510e502f605e803cabb3201c21995d90ce9571e21e8b44801f075c007556fabda1d644038f8f2b8e55bc41186c4abdb1d644038857293a0fa40a78b3b282a3182af5c171055e171c33c559f96da567c5bb55c186121594ae88765054a5702184c76306121da2961cbcb166d1d665d3926d0eb24b0ca9755e9abce1ec46308b3cabcf318459c4c2d8022393c05280131859578e15295e3011957969d78b28abc7094410155d99a7a13b4219807100e65762af0cb8516ee2cac64b8af8abbf086c10155dd81221f4cae655bb8cea15ac311956f2b7602443e955db8ede4eba961c7391f1e571c8cf84e92a1a1d8c9f180710f9606fc1334759974e49b43a895c70eb21874a0287512a321c5c3b282d325851d665d3926d0eb21d442a095c71046137caed95190c46039407687171f0e155403a55db974e49b43ac87510a82571c26f86230e2e56eaae3cf8f1a7a13b421980730ed2083415793e0aa5754ac42d55c5844e0dd2ad8ce0316a1567e5b98e0316dd08ce119949d2afa188a936cba724da201caed8ba72b7a15049368807272634ec42b87f12b8e137c7f69231033a10bc16993e8aa67112459652c1a34e2842936cba701de54ccad8859d247a34f4a0291d709d249b419c87312a32511496095c50fe2126c69881b92b3d5716a8c8555011655841688764a5831674a228d3d280a0ce45d380ef2b8a1fc424d849707564b02ae2c59d1a7a501430e876505a25552ad8d533174e571410685650866467c93685412b621fd43b095190c4603b4072944500ea54a404555b1974e5714106919f0a82159493684330c46546407680e52b6157165d395c52bb749b43a5807100e61644a8695d98cf63e7c00b93e0a113)) (q (ReplayFast.packedGroup 6 0x3049b982572af54dce2c894610ad602349b987649edb3eccb1589b50182592c7b680ef0182195c2c886730866467ca1185410c4648760ce921c9edb03bc0608fb30cae1d04b2595590b2219cc1f39423055620b490e819d193126d606080ef10ae26d47b69442a6e71f4cabc8729233d26d64da80ef01823cac7d993732c9a4d0440f9630a6e726d407780c11f661ca4b268e2e936b03bc0608f2b10ae3ecc39d80c10e8e467c9a089a30e92267c39789a70976195c4da821118aa270447e89b718ba023c046950d041a21643d79373048a0e54435826f0626549a7d9cba7018203bc7d99651174e03040778f2b1f660304077963eaca3592c2c895d5ac9619cc73183e705560ac403a819d13d25754ab4563fac9a58fab27d5ab2c9b19cc1f0564b8cf60f6c3b44fb3974e0304a2182ab0cee05b433a856b01de0f7c60282dd13d23f1c7d98012a9d353a45c95649aaca2162b23d4dd247d591633a86770b22059c03a5643a166559aadec7310e6656f2b20c41d10ad4dceab4915b1c9e451c9b980a2ac7f4d044f44257aa3a095c009563d854e080ab1bd5651c4154fe5b08e6f174909fe13f8310a98726fc63794c2a6d711245a6518783ae2bc2731c2b307cd195e06080ef0cae398c2ce861d280a3cde98b8f372ab5398e731882d1cc6207c32b862301ca0304731953f19e603bcb1b950d10423e1c73184bb0182195c679953f265603bc3119637233e4c6c68a874916fe2b3c5498b61173a293c5798b0d26d6461ab1bc0e501da54fc26f8747262e01d4a079630aa7f1bd4272882f2631398e06086571cc6150430d953f233e58dab1dc40f18f954fe37a84e52ab5532e2248b4e9cc7195c31180e513d2030432b80ef0c4603b40728e630b22532aa8dcc5d1dd734945a74e63a62e01d4a8d83de8caf030407786570b3a34f469f931707c205bca9f4657818203bc7318eeb0a8258ec4168656ac7718e433a563986f605041ba4eeb818203bc731934119e612ec77584ed09d601c4b1c87470e6a58c498d963b07d2536ca8f8b950dce300c5029531175158ee1ef81ff051948fe009951d1f660bfc4084eeb818203bc73193410dea58e43a18741215a3c8c02980710cea0834410882f247e4cb47754ef5aaca2d3c5b08b9d16fe13ec77a551daa3a004ab1cc0c101de398cb1bcba726824c6c4f45635a636023cad5c76306121f4aa9fc6f509c24c5caad83df07c21f34a8dc2ab2b55398e2c88433262e1bd41ef83e12ab605bc3e682ab054e54fa060ce63200e201cb1580c09cc7030440f80c11cc6401ca8d874728c2467cb1a4f89812a3e22b0ec34d2c395706ae08926aa37030473190072a36467c27496358b3a20b4b19d5bf0c4558c6046808f011630b2a8dc0c10e9a401ca8780c11cc6546c30e962fa5925012b16cba317362eb45898b552c331ec46ea52c9905e4b2416e8376ab77380c59b551b8a82398c31196231cc6137c06085410c4603b403a80e5200e56ec4108f871f161552731d007018213ac3a3874d0e6a543c060900709d61cd43a6874709da34f4219951b075a398cadf83769cc70fa4717951f175255944218e6313f953265d48ba52a6253244fe551b80e61f6cb0c823103fe1da4a8d50078182401cb168827293558b680380c10e8234fcb15c82710a158a6ab28bcb282b2844295cebd0a55401e06087410e861ca439d86f5282a401c30e92c91042553ab13c153164e2c8c57d8ae1048a1ec41ce961b889e378c5e5554faa9e08645978afd16722cf427d93d3048a1ec43894ef588923bd2964c82f06f1401ea0a84e501821d043a187290e76586c80395072592194c32295a2a593188c41092c8ac4b37bc57d52c98c7a4b2433b80530d8a06e40e195a30772052a803d61b282a139406087410e861ca439d900717522cec0a9959b164e2c8c57d8a0b162d588eadf949d1bfe5886049950aa00f208480386532b45401e31e8623259219dc029882f200e1b140dc81c30296054caba561ba82a139406086f52c360eb4a228374ac3b0e749c2561ba82a0304394873b2c3638bc106961c9c5f0c2431e8e2eac37030437a873b0e52505427287432c36588430d883906f15886995961faaca570442c561da93a542c4168622ac3715ac4168821105e188c1ba80ed259210d433b82d31f161d92a0ac0c10e821ca439d86f5215a34fca0a961aa9ef53dc5b855c1ab82285ab0dc7412ab234fc3a186f52c3653e43a095590dea0eb4adf8378ac371d0c3ed94f92c3356fc1bd561797262c2c5a68a6916455496a928b26ac2b245c5e88ee6ac1f17b444556078d2a2ea2ab7c75916dd48f6ab78b848eb31a545d1428d86f60dd41d980f081831d6437a80c1247a0a343528d3f0a6a1cac3a2873d2a322eac5d087b10d4a2dd45888b3f17d219fc25d800b085621cc5d38245089e0d345e59617142256847678ddf071e03dc6d18641170557ee7738b02851b03042ce87590dea0a34393872b0e5a34fc30e8b3f2bf6555410c55fb96ca2eac2ec8b3f0cfe2d4cafcc443226157de448903ca2634a24364428d8182167433f87590dea0a3439e873f1a7e187459f8ba116222ebc10c955516a632545018fb79bbe3b9a698d13119290a36060923d0b3a19fc3ac80ef09762e845d587b11a6234fc5b286a7280a17647db886d0eae2e845d587b1175e) (ReplayFast.packedGroup 6 0x3bd6119851f0b3a3fda68ac6f50a3e14ac119859d0e7a556427384b30cfa06540b680751a2a107488888030fe252fc4024d158a3e08cc2ce873d2ab214acadc4a51848a2c0a3fac22706f1147e29582330a3e1fd435286a70cfe12ec52880c1003212d433e8171012656aca594a518466147c3fa86a501de12ecabd8d148a3f294411987f5280a1a9c295859d01de1bd43a084dd0bd60304a3486b5243605bc338816d1042147c8e985c9011a195ca8e82391de9474e35a851f0b9256ba3faca510a5608cc2ce873b28c200643a3874900a6467c35294050c3a1a9c30b80ef097619f43fa91d31fea05c40498091036653743ea814523d657028e9d1d31e6e53aa8e9c86b0672508c24d849707723c4a3faca510e761d1c8cf852b0cfa08cc2ce874928c21a94a02861d0cfe03bc5dc8bd9061254dc3d787c10fea0b4c1688015036656041bd95051c42573a528c2330d4a19fc07784bb14a2474c3a784d5018255ecac35469a9ca54da528c233280a1a9c30b852b0b3a2944a3491d72bfe12d4ac7958ca97f0a8ca5f546994a208cc35294050c2e14ac2ce80ef0dea1cfc26e80c12c1e19f40b7816d2c560a9c101946904ba21bc04a9646ac57010401e8640ac1f19c49864a51abfe13545d38bb90f5e2942affc23301de03045d3957ba80a0aacabd51d3846603bc26e80c123a62e9cabdd4050ed25396338921aa8d30ce4a1182e2a3a71374a02859d054e0aaca34930ca30f1cec3a384ee936b0b4c3b4452b936a20842954c77a8460f8a394cb61173a496c5b8466f965e2cc492d8b388a57461c4da82330cde167433f80ef097614ac5f486a523a63e2400d872909de1d3439a95a118ee0ae469a8343259353e491882e3040a536c5ca8b712c1e2dfa69ac8671a6931dea6d8ca1172a2dc45bf85ed29ca222a394c233230e26d439487411f12568425d8c768a57461c4da82330b3a4b247c4957b09da13bc39a95a10a5555ee4da881f2af5560624d8835092955ee119940523a6135496491871f1655ec7b651d3846619bc07791d2aaf708cc3368bb90ece0aac06052c9a30e26d4119866d0b3a1ca43a08f8b0ec64b2429584e6a59308cc33780ef09ba50148e9d21b0181461e4da8821046626d439d859d0e8e13bca02861d0e9219bc0779187261a4b24a7c5187846626d439d859d0e8e13bca02861d0c2e1d2402994610e5e19b433f80ef17722f645108f510f5e1fd415582d305a21b140e181b9028a126c8e9837d072221645088a151bbe33dc6ed8e532bfe461ca61cb2f16022d7c7738b42a30f46ec36591871699474e10c8859165e2ccc8e98b38936b2e9c4da82330cda12ec5dc83090f5e530cabd9580ac233d4442955818cfe2164ac08a10aaf726d4119866d0612288400a81b917b219fc07784d5280a1a9415582d3059e55ec436849b1f3a572650a8b6515a22eaaabdc9b5046619b418494c309aa2ee43d787bf14a126d6119866f0b3a03bc98680c0846f0a9c1f34233846e12d44da962b046619d2a77cb4116ce2e8c5c28b7709f60d34a2754e98ca64caaa5ed4db2979539e0a98b24a9871aec35e80149edb536c9b94233846e12d4106823304ae26d47b684b5041a005435d852b09761374a61452b903e12ecb248a11141e3b0c6418ba90a56547ca6d94ee8a5712ec26b852aa987207c68a513f881e0eb47cfc3df05fa125a41ccb9516c22c345bf8b2516e22bcc2f6925e8fb71bd426d8657a84653a403a4233936a530c11b84b504ae195c4da87470e921cec00d801901de20e411984ef00e201cc3ed8231051a53e2119c9b5105a26d411b84b504ae195c39d823290731d1c39d886b107213bc038913e907358cc41c867b1ef23e7a32bc9b50cae530e43288509c033c4c24c4657936a1cec3a38e0109de01cc11b84b5041a530c41087490d8a02544138656a98726d439787470e7608dc25a82571c021d2400d84ef00e608c425d8f231042536c5ca94c329cd380611b84b50cf6059c26c8075136a083412b80ef09762084abd872f0e921cec36294eb262e209c700557b80ea21aca118339105e125aabccb5d16da2deca9e8b92a9d753acab6ca111dd535c66b88ae8aacf1a5469855279636084458154e985465842a6cc44916a5535e5a38b45299336bc5725415935a1b2aa07c5ed1ab909fe151827f05c5195e00a833d0cad3ece17e83de9c03195c16783de936b08dc25a8257174d195e2dc85c71021095e106863d0612005211bcfb301820f1432b84bb04ae26d41f482370cea19dcab696450b2237fc1ed881f083a0b74a30809529ae5434a8f874d298e3804a9842379f6658ac11b5373973a2d845bf8ba52aca48fe9e98d0c846f03047d989b504ae42cc33d83e92c86207c1ed820d046e532437a87290e8653547b6c8212b9108de12b80c10cae3ecc4da9643216619ec1ed8167041a1cec3a4872f28c201cc2cb8439046e5364435923e936b095c7d980c10cae03bc42b89b52ada503cb2249b5a166083425d89b52c860f7c15680130d76207c68a84bb0e8231deab2941510b126d6859820d09761cec3a387490e5e13acab383df055a004c35d882d0c4603144da8b0b16462e4ca74821113820d141ca8c76936b2c9458694db172a08445b08b7f09f630ca12bcfb3018226d47b68c050cea19dca21816d07b60b742c894610ad6))) (q (q (ReplayFast.packedGroup 6 0x285cafb8b28abe7087c11493e117d257cab22c4252c8708b45f49174ac7f0b743c58225246215949f0563997d2215ab14cba51b9a1f828c6c87322213456556918d1a29518655695b90f2a3454a308ba70e0208b41128be927c245d42b29230a8c32ab43ca8d150e7e56e4a7c87950e025184428911105ba2fa2b08c69f0d3a359aaeac56d282e4d54ac1c67d032a4822556cba1155a2eac3d89583167e2ebcadc844f179628445078ddb190624cc79995d52c2208ac5d387010eda4d6c5a9915d87524572b08cb3f175e2eac56b8a57174e2ca4ace91b1275e5404ae4858b0eda060414d87650ed2228c2b589070fa60b9414f55d597422ab45d587b12b062cfc5e58a111bbe113c5d78ba71622054c90c824516523f341c8839d15ee56e4aff95d4ac1f19445d9515d8456457438055ff8de61e3498955d58e02575411682250ad64f82aeac7012b5608b42b29490ab971b6438651a78eda2952556cba70f061cf439f95832b72469c3808205045a08949f085650ada01d45888b65167e27a40b280e1018603dc5d08825069a09140868af7008a0e7455652c781da4b1a8d3d583174e1e0c39f8baf16522cfc1a383f7089e24d45888395234d24d649a8a11079e216c14d8eacab930fdc1a383ceab83113c96a523b8db648eaadec57700e956e63788236ab5f0fdc6a355839a2a1bcc5d3878d2412560c0b393172b2e563aac1cd15174e48240b3878d2b061db45d08bab175e2ca43d895af2b6e19fc71155b7a846563aadac44916a956be5a994d923ce2f1aac7c67b0ebe0f92ac6c85d10b24fd43d8936aab0f104416a83deab0734543c18ba6aaf7501433b556989f6357438885ed14a153ae122838ca9cb1a545ab54bfaad23012a59cb6709f62e1268ac0c11a2a2e9c3808e89254a5184a0b946917d245d420f80750aca4d04b1a546985ba56a4a349174a8c31cfc3f88a0d0ec94a9695288509d1333cc1168be89a2b03047448ba72966345451094bf28c1537698b83e0a97f545c0e294b0a9674c6c15992d10aca15ac3b2822300ea1f4c0b395171cc53456a0b8d1513d1518651095ab0ada19b42b295d52c9d34560b791d7180a19f4ad495170aca15ac03a8d150021505e2b684b90ec61714ad552d1a6360acc101856b0eca0c343e952c99962216a963d4050c4d4a1628584b8a3d719dc33a81670ac201d28ebc16f180a486c1f0867d280a06842c986b8a30f189c968861e9fef03043804e89974e201438b8e892b9652c277ac3ab29213a265d388050e2e1cfc06094b102da3a24380822d044a19dc33e94050aca15b498686b913d234560e08d149d131c5c40294b10e0205b450687691d121594a218a0d1d1201d40d083e49d130b741f24d15833e030a402c7c325091f6e8f9822e8e2f15ac3e087628d6b101c422465d8c3e189c075865a8caf08b43804327914e243419345eb85ba5012295c0731fed147e1f083e5060e0ada1a1c2dd08710ae60b78bcc84ff36745bf4233875a29b2060c237103e0302077c01502da19f2060c23701de03045d38717177103be11980ef0d4a2fa413f84332b1d09fe11980ef17d2107435286ab046e14ac2ce87270e5644442f5955909ce21cc33e84b30fb605b400a87170b9103be11b852b046619fc13f80ef01822e9c5dc95bd0f5e39f426a95c910b103be11980ef05725014a7282b92b6a08ca15cc65d04ff08cc077827f280a137406094e5046609fc11b84dd0182501437a852b0cfa54dc0b7871b2c7a278a13fc2370e56195a11bcef504fe34d4295851f0466167411b84ef09da20843a69187086619f43558be90036006433f84bb0d6a05c404980912b560d0c15c92c88d6b08cc13f8ef51d122fa213fc51f046e10cc119859d09da14ac77a867d0d56006413f817101261ad4ad58ba68d6b147c11b843304661674276852b1dea19f400c86ab04fe05c404891d709de1504ac68be90cfe1ad45ec82d32c211ad6277874b09da006c25d94db0572560ca8c800b2462201410286eb173109fe28f8237086608cc2ce84ed0a563bd433e8be92a22475c077841d2a6e05b468a87510d6a172400a832b04fd345628f8237086608cc2ce84ed0a563bd433e816d17d21074a8891d701de345442951d395362b5c5d08b1108ce2e62803cba116222e646de8b289a2b1fc468a4ef58a3e08dc32ec52b1cf90efe5a98401165108de1198ef50a3e08dc80384d70a560efc35584b50cfa3fd4410859d230e34d43a1801902e202441a1801b0366024c5f486f5097656ac15c82e3246203cc029882d028a58a4aba43bf904a08cc2ce86f5046e401c00d84b509ae3bd45f480190d5614ac33e8171012602448e981b31fea053c259851f2b1a19748a180f3077d474e69d8c710eae56ac19a92c6877f0efc39f887310a60fa45d08bab167e2d4c3d89416877f014c1df5143a46258e277ac237200e12d428f852b04661674adc4d99967e14745a94d15a97e0f7a32bc52b04661674aac95b8846f147c29582330b3a08dc3a095590cfa065403a95b7083a209c888453da62e0a3211bcd150dea147c29582330b3a03bc77a8be90d56107488888730cae474c29a853d28d21ad48a184d71b3208da8e9d55909ce17aca9b84b30d6a19f42e4816d00293bd6119859d01de3bd403a81672619450ea7285c8846f450c0b682370115) (ReplayFast.packedGroup 6 0x2dd43698b3f0e962d9426489b918c6320c61482050d2a34c4422861516a60fa406294a285732ebc3a58b650572264c507885910ba1ebc21d96570f0e51aca07967117050ae61e283570e962d943698eaf09922b5c52b89b918c6320c61496430dce0814165876d057228547298695108a1b2c30a83e9030a0314a05837d03ae0ebc57b42b995ae2a6c52b885910ba1ebc3dd843b147251ac15c8b52ad23082c88a477fa12e1dfa822d1ab20895a3e1268c0a97af13244dc8c6317ad5a3630a860b01aa35ea3aac7890ea95a2615593512cd627a2b43c4172b8946ae3bd91aaad07089ca605681a33e189ab3fd2051acd574638b95d10025517600d945cacf30874a6055d18f8657426d0c56d097236847d6558f844e3704b35808d2b1d59ae10d82a905c5597e0238530abef15b452e53b181ba4ec2adbcb39192a2d32ac7c99d0116023c01d803f192a0a3c1d480a2aa07159498d53c78d2a27ba9cad1d7272a00429ccc56d0e2e201407752c1a56e01d28f7c1670cf932ae4be85650ed125f69e380748ff31554aef87af27311d5620b83370556089c17143a5874a47bc5d38cab167e2ebc55683a50ff61fe43b68b1117322e8456b8a570eaa14943eb87891ee205e48c18b5304324b040e4897d2a062dd24bec6d314aa1a54b3e967b13fa281c5f08c5d1ca625f43668ceb0bb54b0659f8423093e126c1c8843b25823182655cba7175e0e943b68b11155a2e645d087550fae1e247b887872b1e5014a818b292b6e349c6558b52ab1f2ab43aa8ba117322c445d781790eda1b4c56b8a9b14ae14945ba8a550d2a59f4b3d8a0313fa281c5f08ddb18ba394c4be824319d657da8e9c1ab0d9946a698b958e874b0e945d35007a5b61b245f085a917c725f4b4143a5874a03045888aad17321d54b2f8be30d4a321442b965d16a6189c594819d1fa601d420e8b3e97c70e9469d8ba116222d4cb3c83a5155a1d54060965f200e2ca41e2883d0a4a1f5c5888be3173208445a98b7517422b5c52b94d923a609141a28dd525be132c3dc8925125632f4729836914c2182489b5007a46259744298be90fe20aac2aa8bd92d010e961d28ba699572eec5e343a5874a54646558aad0eaa0e945888b99165246a43008baf17421b4c56b8a570a4a59ac5088a0f1d86320c80389f91eca4a0c0318957099a1294b33c34511c532ae55683a5195551ae7e3946b13d146a61d28b29175e2ab40608b9917421b4c5888ad71536295c3aa85250fae2dd48d482190d2a59f4b3d8b3f2d0e599c7678cf71bb6090c722967f170617b49c689130c5e2fc4903885d03622ae2b3fd66f13d259c60b791d719220f9c35e82b10021599e4d68a0314223d94675885900c62f843dd89812bef2efc2ed89110d9946a65568cab962232ac5cc4e45a6363cac2b2942299572ca41088baf077e2d4ca6c8cab1c350e965d78aad01822e645d086d316222b5c54d8a570eaa14943eb8e452c1e2bdc1d28b3f20b62d4c8d48b8318c228445078a151d86376c6418e5313f2090c88c9529269e366e0318be11302366aa94c7b90a021c326cdcbbf0bb6366a8d4d667288a190cb3790ff0c4a501407283392ce227a21d2d6670da64c5cb2b843b10ba284450a8a171d8633dc729889113f20e94b438b52874b583c57b860115ae295c29283a503ae46a42398313080a54a45c186cb230220fc03195f70dcd54a6321966f21fe1894a0280e5055654a44f44e45975e2ab45cc8ba116221d545ba8e452cfe2cfc36985250fae5a243dc8ceb2d174e3c5085689acf61b4cb3e869515ae295cb458a0f142a320c729911900c62604b44568b8da659f434a8ad71536295c42c885d0f7641145018a071d86394c4bd56898bb61b22b3dc9f90ef659eab3fc40f2d0e595c5e683df0aca59fc0b682b10e2e0052b43c7172d0b116422d94b09c8b2dd45888b531c8a59e659f94d1acf22522722cb11175e2d4cb3a86d30a4a1f5c34a967d2d0a595c03985650bc653443d787c10f862164a588a0f02da320c72254d190de5342b42c69515ae2a6c52b843b10ba28445078a151bb6320c729824326f2018c5f089812d061ee46ea5683977e176c0e786ccad034d444f4567fa63605bc4f4567d8ef2590cb3dcbbb14a959e67db8a10acef2494773567593f22eec6df5673a80a510ab38c2a92a5159be2b69284ab6f059cadb5503a80a4b1c0769502acd7217421d966aacdb4b1c03a566bacce59a6a119654accf1e1c2b285e309be1a8c2d15665813a027c23b5663887659524c1d41f1305598610c8b36a28f00448a3565f8f0a15942f186a90b4525ee36586c91222229c4bd85db09961614373565da462215ab2dc7070c5d411688c9044acb325ec2ed44d18d3e1342a68d4d110220bf43b35657a62e59561f083df02ce593a6dfc77b1b7d090e12187bb1815594e04f809b2ca3091413a564f855601d2b26c039006e1c42b23cbe928853e0e3dd8f82a6b315942d1431b86364d629bbc40926ed4d3e34c934e9bfb12ec6fe8236ac8b0b449d34a39a6f228e2b21c4cb0ef21b9ab1fc0d507fe0db2afbcc2b12ae1332820c7b9208157ce2858040999f01cc66754618aca53d28c6c0e50c4d3456b1f9642955b2ab4adc94611a2a2e9c3c5870117422eac3d895f3167e2c448c696450431463659f8bab16a646346a784432c7e)) (q (ReplayFast.packedGroup 6 0x591cac78b2917421b4c7fa91fb0eda2ab400387510e9e2eac3d8804d1987330c42c51fb97062ab400387510e9e551c5d08bab0f62013406091fb0ca22dd42f6969f167e5314b44c41517d20cd4a0b9688a3f72e0c5d08bab0f6247ec30f8b750bda531459f969f92e241428fdcb8317561ec433f86a50d522fa45ba85ed1d0e13c42a485cb1d0a179c36485bb13561d9c4b882ab167d3fd655680070ea21d3caa39647076a013432591fb155a001c3a7864b17421d44aa39647076a0134ac780c11fea59bc3258bab0f620ed402686a50d522fa463883352cd65a244f48b3f021a05247838c910bce15242788bcb1bba33628fdc791179e1aac0ef814d029603a40c88c9123f53fd642b841518e210a42b2867b2b7e3fd40a4569d89fe304a8fdc5e70cf619dc21991faad37215caa35647ac8e2e9ab4cc6510c3d591eac79547000e2e845d58b532c8e0fa443984ab17ce5a5a255c7b10da62ca454d8a57167e110c1a38d4f1422283c48d8ddb11c624cc6688cd90956554c1e780b903e20bbc44189072272386ab4bd41f2ce31aa44285647800e551c43995eb179e1aac42a55eb90a6551a661ca1114263b0c6ed8e910fc2172c36987b11bfa330aae6cbcf10ad0cae3c9809706564fa43b485c10fa5567622183eb068e24d2ac7d547155a001c3a88ba117561b4c3d8959d2b1e2e9c1d4842506ea109442b876d040a1ba44db8c5d084a215c3c98bcf0f223dfc5e58b3eab3b001caa38ba710e64f6a7bfc1671efe25f2ac7c3a9084a57145f45571818a4ff29edd3db25e955861138074aa8f2ab4003952e846f48a4075960f046e50121aec35d0dd55476ae28074a947501430f5499a8f648a4a468c7ca8df0944a37548b93e60a3aa35c2b304054e665d68b552bd62d020ccc19703320dda9accb731c062dda980cb811c062e1294fc0b301b148a6328932a846f4fb411b50a99ace4264a458876a08b1e1ca814faf846207fc6554da185560f92044c0890dd535f617e881097af059c33d85bf2d0a0f824e7c3a51389260e18383e0900703146ce47f9925a0e323f9c6a51a964e4c4288cdf1bae064ca4c477fa846116424d43a5937232f4854897685730ea4113828e800f001c5d34089868e082c5eb8d7d12ed001e003883d074a1d2c3eb8aad0f0a03045d08b9916ca1b4c04487f3167e0ae43fc8a11142a246c729880316520d1c3bf8b75190a215c31383e9018a53b41b3477f9d861324614877f0dcd200e3c280c12cba4bd440193588eff0b2c54d8a57068e082c4719099139e1dfa3fcc7f313050ae635287f916e902261d2874b16ca2ab45cc80070f0a02245ba82b9167e1fe44c18a0f126619dc33a814f0aca59749c98b2910d22d4c221847c93072cfc4a48d3b16a51fe62648ad714ae20f43eb867f17d20aec6308a11141e2854767889d1ca6185484b86cb0306423a15cc2b92c8d1fce3c280c10ff2260c038807326b21fcca5747f997d219b4a9b4559a68227ba15cc3370f0a4e6420e968881131e1406086a50cee19d442b935510a2189c2b287f10f9a573420e950a800f2e9c55683a50e960ae452b8a9b15ae2e845cc8b65175e1b4c7578089167e001c5c184fb096231845088a0f1d8633dc6ed8c83126615646fe92ef237618d48d591190cba1eec5f08b29177e06b4a8044b189f619fca0282bb18c228445078a1519ee376c6418e53237618d442286cb0f7606a4976400781122cfc1d2874b16ca2ebc5d08aad17321b4c7578ad71536295c15c86010cbe18ac2588c611422283c7618ddb190624cc2ac8dfd25de46ac88c88a3110a241c0038b290c4e463407695bf1b42159403a8f7113d20aa43fc400791a60d1ca8095c911c602e40ac85ff00fa001c14f45599372320c977904489632cfc33f94050d461a9c6988789066e2d4c0608c611422283c6ed8c831b42567411395612b1d02261d2874b16ca2ebc5d08aad17321b4c7578ad71536295c15c80891422283c7618cf71bb6320c6fe92ef294615642588b830cba46ec6ae914d16521eec2fc8f65240a227c6b3887d114e07a40d289e9297e3e2460244b185722e845568b990da602245088ddb1d8637f4a5184b12ce227a4a8e922889630e9455682b9175e02245078c8317422e643698a111bb63b0c6fe94a30ab212c43e087c32962071494f44b1874a2ab415c8baf0112283c6418ba117321b4c5088ddb1d8637f4a5185590e963ebc4f4816f26024d0464895710aca1794b42833109622d4caa38b290eda2f1a2acc67f280a21143c4833707d25a22044c2b9074a1d2c556885910ba1ebc21d922902de475cb38921b1f125014a5f85590386022432d861ea4533f1ca3589e90f123dc42b6940524515a5667b8ddb19aa45346098634ad272c544a48b16aa3b398c3f5816d2ba13ebe1598c1b1f5e1d942b5806f0eda59cc61386bd040a021ca8e54a38ada36840b386a70cf546a6050809b157e13ec2974a3989f63eea2acc237233e48a47b844b18eaa5014b2b897d00ea0f7496391a9046d0ae655683a50e96197c52b8a9b15ae2e845cc8b65175e2dd43698eaf05722ca42588993141e216442e87af1f6210ec5ba8baf16ca4cfca07876d170659c4a3544b189921b4c4dc8c831852590c90293770416359c44f8d4d213215644bb834b10fa13d425842b9975e2dd415c8b3f1fd6) (ReplayFast.packedGroup 6 0x1b4cb0e96fa94e303ac1d9865314e12f7e0038747250e20843a4873b17be2d7459b8b0916f613ec10c962f15de113cb0e4bdf800e1d1c94388210e922f7c5808b2f16b20864b178ae7089e0914080839d18c242e66f0838c97bf1b4c0038465250e1d2439d87d7217228bc5578b3315fa29ccb7084fb0f76492c58a954317be2b8c32990a1072a35fcb7ece0d13892f7e27d86d3008a0e8c83f89b713fa23d497789f91eca2f7c13b524b89f62bf4b178ae3249635fa85cc007250e1d2410c962f21722c14575844f073a4b54b76cddf21cd42e627d96ed15be42e463056ed8da65bb2b17c0eb0ca658bc99547f99ae604041ce87f913355bee6088ae4adf327146bf4ce589920ddc1ba80c5040a3392b7bc1fd007d5bc6a6796e39a622d2a943c0070e8e4a1cb7295c10da61d24b7196f5089e3b6c1f896f32de217b4b5756f59686539469856f3adce0fc422196ef2de328fc55f8a8321522da2b77c4fb1a455b9e5a28b470d2a371ab71c0070e8e4a1cb7295c108ca3b6aae0cb3316622cbca068dc69db71d1c3eb8edb146e2adc5ab8b5921ab4e346304edb8da61d2486a96e31db6280c6ef8cf72ad22c141ce95c09db73fac3a486d3223246ac4dc8edb19f64bbc8ed8c612dce284491e8cf72ad15b8e3a486d30e8e27144e58c0f1372320c76d89691212394c5098cfb23b6591c02296e3147248f2b71d1192dc600e48b150d58e8e1b4c3a490d5140627f45038ec31d7a33dc6ed8c5d1ca633ec97796472c9a4a44ab48b0516d2090c4fc844f22560fec85450d59fd61d1c369874913723b6c67d92ef23b6435491e96ed89f65bae63096e99bba35fa86ad11923564354b7351dba3b62c12b73cc61142a394c5088ddf2dce1b2c0d4824526ad5b9e369964d048635fc27d84f9157e22a286ad1191396303c4b48e531426591c94890d4adcb208400356e3a23214bc29680a1099229fc8b15287800e1cec3a38a4715162d745638b37299e5b8c943899319ee320c4d68a111d76458ab71c0070c56437ab70cb331d333a6468656df9d922dfab6ec44f16613b26a6d8b7116c22cec2f684fb1d922c32b57cb4516ae5abc58156718f3e59c2b6dc39516513b261a68ec91afd3dce33a8f730cf95b66080839d07155b5e307854381aa150a843c695210d5b568648b82993f327c42b56d3973e5b465a88ee7161d5b3e5ce8b4f1dce2c32b66c1d715e55b2e5b78a7f157639945b44567812600642b381710cf9316e8ba867705ba064c03a41a788e211cc17381a718b55b26b2e85650ec55b1e59086d3164533fe67f89fcad8b1b642675583a6aa14acac156c3ac122c72ac1c56d26aa560ca2e56c1a476227ab5fc56b14b95af62b58a7cad771404b4e443597ca0b4c21a56b9836e07040a5559187525642992cb9f172655bc99256b7a9f63b6a5fbc56517ed5ad619a8494ad672ddc5c28d6116555ac67738ba0ad5f13ec608cee7182235fa133c1b3031e099ab55c39106ed5a9e5988a511f995a6e5b78a511ae15a5e3b280a90e014be65f4879d25f15a267b88716a1531b4c34a884514063b0cb2189fd12623b3c2648c29267e182c30a877b103617c41e883cf02fa07b48545647959646a455b55eb820e2ae2ac7c013002a268aaa3d28716b94e8eaae8ba8a58f17e45e1528797262db4a078b7aa4fb2ce45998b2f29e63572939cb6f16d239d45ab4ff596122d2c7738b369fe7075c9394d6b876a127212bc56d04ad330e03792c69923039ca784c87821a00f25ebc0e927452f4e44d8912955b092c45a4543819a2af2255d5bf0c4d001e0038aad1731001e0038ba681773fcc28140079742001c5d587b10da63fd457b958f16522b5c54d8a572a8e2ab43a784ab0eda2f3c3c981790d5649f403280bb16ea2f5c59f854317065a7c42c85f90bee28445098ec31d22309c8308bd28a871ec432190ff0a86330a5ebc6ab17ae510a05dc1790eda1ec43698ad7153602ec59f969f0be62f6c64389b697b71b4c6b540bb81a605e43b686d315ae2a6c52b865f02ce32445c185ed17b636b405d89929923324433d9685250d49f65948bab10e62d4c93e96ab167d49f65e786ab0ea32f9c42a44abaa8e001c06084ab0ea21a9431394c529ea1594adf4d6b984e2af437347518ea212acaa380072d365a9c63847519fea2bdc5ba84ab01822e840038bab0f621b4cac78b292a8e2ab43a787510d522fa493e968918e20cd459f966b2d5e0d1c33f8ad7153659bc4f480ab072e2f2c5088a0f12360e9444e8d6b157912ae0038bab1742563caa3887316a657ac1f49697095549f67fa8af716ea03045d0800717561ec4ac78b292a8e2ab43a8867f2c8e5a2493e8b3ead5f2e0cb56c5ed2d3d49f61a380d3072e2f2c5088ecf123649f2b23c00717562e84ac7954710e62d4caf5964707d212aab55c3eb09555aa6311861f22fa5272b53c5651c5d5a9674285e70b761d8ab50c2ab26a1591e354941f10a53fd67fa8ba6a6132fa44258335092d47ee182820104bd3fd65d0800717561ec4369958f16522b5c54d8a57155a1d3caa396470cbe3fd45c191fb0eda2f3c0bc86ab03be5a843288b750bda3a1cb4f84ff0a022cfc98480c517b602ec4c989c52d47244c759cc1319a102ee26583450da617b4b4f89b9184e084c55e8885020a02ec469891302b633dc0d78eb2ad43)))) (q (q (q (ReplayFast.packedGroup 6 0x1c41081868ea7127ca8481b7010d082610c8afd165a5b94b0c952a830f082485084b1000e1d4c130874d0e923f4c93b8b3914962a3c5658b6f17262c8c5be8b5f089e17b46308df71cda28445098a17169a3b0c767891b1bbe238c748889107d60e4c7f3818724f6426c97289f4a4ef42847e99273166e2d745b68b7b089e5aca939d70501113f4e5cf8b73172e1b4ca274753841212c400387530e8e3f4cb7294f927b2527a7e9d6bb173d1d4e10484b10ea649dc69d8b3917262c2c5918fd3169940765a58b3716422db457784431d3d38ae7678ebd19ee394c3088e2b0a6137de3eb8d3510ce40743b694db2aca484a044c6d30f6259dc939970d2de24f4c3b98771099217646fb8b33147e2afc5418d4f1422283c7618088ae1b2c745358b18ae0b1f5c69a8867203a1db459295652de349cc369921327a72cbcb568b58a4e74f4c93956e584322ce2a27cb8129be513ab70d1dd0c155aee10484b1000e49dc3a38b3d172e2c9c58794fb0da60d1c47089b7122e349c534876d1a6a2d4293bc00709621d4c43282092cc249dc10c961f8cfe4e4c59d527784322ccc5988dc7165d082625880072c3e08243a683b12dca2f7c59c8b6f17262d7c5be844f099217642f6885d142228547678ebd19ee394c30885312c1638ae48986cf018a010c93b4bdf84c249c2104d61f000e12c42b3875317be149459c8b6f17262c2c1a6844f2dca2b2c5478a4b16fa21742f68a11142a3b3c47c8cf711c6394c7f389131b5a38ac36a86d7020a4f6443c8b4d112e0c841cc92db0092082413b561f800e12c42b38b3d173e2e5c5ef86d30e9a5b94b708b62a4e35bc41ab927116ba2db48328b7aa4e31ec49388b332c3e2cba938c7b10da62f2c5088ec31d7a33dc6ed96472c9a49cc386870f19c649c45ac96bb122549c676184c918521b9c16581eb069a49c447156f18ace2cf45cb8b630da65b862b38b732d6e2e044c9940ead6717b4b7756778f622d0c5a3961fa7a639d25efc0070962159c5ef8ba52bc62084a4f55e38ace219c1d69436abab2dc44898b7eab4f28447618c2697bf001c25885672dca4f645ef949fa93e553e59b8afd2c322cb2a4fd28729a24eaa906c7b124194eae58491db0f62353c3699036a50f2d2c57f90d92263113c6b14bdf967a2e5c36996768acf2194a4f8be9285912c600384b11672159c3a18bdf02a62c8a5efc4b1173a159c0038bdf104257522b3cbdf09622e8c5cf8b3917261dbc2b38b23275e1fd694389fc8acf12c43fa91310ace2e72898c4b10fea5c345ce4a4596de2e8cab793aa8feb12c459c844f000e55bc3fa8a4522611fd62588b39089e2f7c5d18f41264912c60038821000e12c43a187410fea2f7caa744b1800e20845ef87f5000e12c43a6950e9d37082c0d344b197be12c45d68b9b16ce2e14686c4fb1d3512c63fa90a117be56ecb7084b1172e2d745bd93ed089e4f4cad388171a1912c67018b2709620fdc6308677141e504e0a7941289632e045298a9715a612c45b155a789f62b1c5458a472586284473696f0aa2b0c2c12f54a38f622eb29f6c7b1172d4d364f982a5012e4d327b6d6b315f1333e2d087ac8feb001c3fa874317be2084aea8ccf075a0eccb0f4ccf8fea56e4b828007105a333ca5147f5800e54543a6970517be159c4108f6c8acf001c1d8874d17be159c8cf950d018219d426c87ad0c3a4fb22b3c0070e9a20841d88bdf1986159c3fa9631043a4734416861f0d465014a2293132bc6574cad384348feb463407287f52809159e53185670a415456b82800717be1d4c327970d0f460304661960f0c3e1a8ca029515075a5114413837505ae125c24f81b703c154565ca95152c595c365ef8753000e5c3406084df0f5a0b7c4179312ae1b2f7cb7280070ea6193cb07861f0c4a013c351940501ca20bcb86837526260b4cb5294170ed215242b58522ae1b0b7c11094172c615c16b8280072dc21d045ef8b612aca2e9459d93a320662f2ab85d4452e13066424c5373a6e62dfc40b953eae0b001c41096e117be575600387430e82014cadc882f105a575466795ff0e0208949f0856b0aca5c1403a8091011a06640708165265a5c1e08a80c2a9cb539471157058fa65a5ab81cddb19ee46ec5b45701967a2e04a7d8b632dff113cb7756e1adca5b82b78ccf71bb650fc31983830e255b865ef80072dc22e6c5bb96fb0e9a5bc2b7dcb85175a29ac5b356f1adc22e6c5ef8b130da62eb43d896ebad162162b74cddf2d9d563e008958ea06b17b481a5677961e5adcb3b8b50adc32f7cb0ed3852b7756ec59e5385ac3a4e14b78561d88ca4e145238b9716da533c5bd87b10bda31847118d47142228543bb83fb19ee394c6d68bd2a70b4c049ac8e0314a62b4c86a4bdf800e1d1c39d874900a62f7c59c8b0b270a208410c8a712bce113c1a68af114220e746ef92d8a70b2f7c5d1800710422dbc003874716be1cec5c984c916fa489c4c2928798ba579a5efc0070e921cec3a38bdf16822d9c4108b85249713ec5cd86d32dd62c4a5efc0070e8e1d24029873b250e20845ef924b166e0864538953aa4971d2439d87470da6492c5998afd165e13ecb748f9ca497014c10c8a7104d2492c5808b4320b62b9a134cb05168e2bac1348cb51dcd492e22784fb24962bfc56f834d186a4e12925c4fb089e) (ReplayFast.packedGroup 6 0x22446af8fdcab07503486ed5cf21ba27f2aaec26709620864b878655077601347a7955d0f06560c38b86fb0a4608a42a787f710121d9408993c4aabb405caae95cea13b5b7c33f909cae1f5bcc34a970f04d21e0c40b86f909763b42b87c695202e573ab86d56715c95bce5a28b1b15d25bc622195c7999645aa768ced12b9d457eae38b4515d20e6c5b48b4515d2457c65accb51b095b9e6ef834d1dfe238c1e7913d023e09349ab4d85869a0e6c6c245bd8866151c25b85bd0a455b8e27885cb0a8d497e1d1925eab831b4c49289291bbe25dc6078a110bee17e4a948cd51df22f0aa7bc393072e2b929f7ca0911223eaa95bc67d0a56164c9f792b70d714c965af865515e14326a7b88e28feb43245084267ab82099c5d187f526493b365258b7d0bda421c31790ed15b93ac675888171d995876b568b84ab83099c41095c116822ddc5cd8b8529461b4c2f6903710b15706133961cab6f4d645b64a27944e5102a4fc5ed2787252421bc971141d099e21b8267232b2e8cab7926d1e8256da133c82104cd435616e807484cf10dc1338b4116ee2e6c5c28b550da63ede2f690371291099e21b82671f6e503484ec677029e31ca7dbc43704ce1f5c7db5017998a27f27dbcfb70cee053c80b8a2f155e57045995017adc6435467fc3f1192a477c77f4c738d2a2d14ae3834d1a4a0fc480b443784ce0bcc21b8391076e0ee4b7288212aee4f0c34a949e886f099c41084b110d60bcc21b8b3917462dbc5c9956f16465b945be83470bda0cec93f938b141e381221bc4b110d620ec13382f30cee19d4850814f086e48f463986551e2633fc52d8a9f15b62ddc5cd8b2b15f233d4369908b872e39da67fc69521162c6a639d6e72de110de0a7886b107631cc84e865506763c4c696849f093a064c0de8437010e0b741484c73ade231cc8ca91db089e33fc7245195963a5bcc5904c7396622c6c8ca8c72a11750341a3869507ee55dc19d849d0876422ab73c6952aee2dc419d85650ad6179440a875b102531ce5bb8b312aee0fdc19d8845271612744fe87af087631ca179c86b09620eb4410883b0cee19d4b8682f3288a15942ca858f2dcd5c3632c96bb06ee51142b285950bc65b9e2ae880b102a0c0c3ea56bb817e064407842f386ee04eca8581bd0931099e133886b05e619fcb5d42f390420bcab3bc81b181a0dda7b9cab90c5d0bce3eb826710d619fc1798fb72cee5c347db42f38fae099c43582f30cfe3edcb3b8f7307660eec10c4f7384ce21ac295867f096239f47b982192dce013491a854d0bc220242918299003608d27b9c52b27de12c41bb8375033e1ae42d085930b323dcc33e950b012602440d980a902961da43ea880f050a0cf2179c67f1f6e5c3cb3b4269ae220d1c13482f2ae232cac6988b16ae1f19fcb8856f39b8e2c62b57d6f52de65b8a7dbd6df1661367e5aa8e291b3d0bce5c28b5524ae2be2134d5cf1406238c2f682f3168d099e33f87d70962099c7db88212d765abcb5d970f04320ecc1345711adbe5aecb7386552e193ede41d88212d763edcb57970fad765b7cb738f4f2e1b5c34aeccb8515f257645aa570dadc634c486acb4714662acc86a57058da61324b7056e7ad765b7c1a6844f2dce5bc65cd86d329dd5b9eb7a96e30da61324b7396e107e217b451f8abf150642a2b6fcb771a622d127dbd6bb1f6e2dc4b6f9677945e2abcb3b8b32adbf5aec13486552dbd5aee59c8ba31a622d327dbcfb70caa09a4b57ca2f155e2ccc59896779682570659b8b2d2a774e346924269a49609a452d8a9f15b62e6c5898b8516aa1b4c67a834d073239da134c44f04d22174698953b14662acc9c6524b96ee2c0c574905b16893ede7db91dbab822cda7dbcfb7170a492c5b34fb7acee5b8c1a696f5089e4cfcb7396f30eda0fc48ed8fb7126959de5988b6d16d21b4cb5742678cfe099c1c883ad076e0ee4410949e84cf12c4133833b2c334e9cb0c86b8a74f16849d3426789622084133867f2cee5b9484e96deacef12c413394910d7216842c985990cfa202c40a83030faa024ca858171002e08ca133c4b104ce0cec1db94fd2c3306840cd849ea9fb3dc435c93a78b322052133c82109624e9c33f8267213a0e441dc949fa14255dc10c94f3162a550c6348ae2a7874f0c5c2509d907619548509577043253cc57e8b152a86427457153c399ea428452d8a9f15b62e6c5898b2b0da60e5473b4267a74e12c402982670772568a133c52b107619649e186b92d1252bc2c987c30cfa3dcc1338f0702854f0e0ef81a1033e126424f81432a120ccc9e153a7896214ac1d68821107639f49d38655009e52447b886b92d1251742f185230a95524621192b6a74f20841d6852b0cfe014c32c949100e21e1c2c98bf72d124f8418487690cfa3dcc3d7801704ce4e9c146814307d20314a4f8b391a8e2e8aa4fd44f29fa527c2278b32a9fb527c5998b85147e2afc5418b7b21522d62a4fcd1b1b39513e5bb8d47166112c600384b1030e389435288330c4619dc30f819101822f3cb1153d396662da45a38e9f15d54b965918b1b16422c748608b18a4ef53f45b951b98d522fa491882df10a5061e2588007030e2084888cd390e761d0c3a091112a565b943d8821916662bf45978b2d09f6176419091b913b61f9a888c82713eb4444b389230830f)) (q (ReplayFast.packedGroup 6 0x4f61338cb304ce12c435486ab027a32345f5413d84ce1aa409b84b1027a0a041d991b9228620ea140d0a129b653e47a788211fa62dc4ab282811796284447185ed16fa49cc5bd4281a1423f4c59c9273166d04f61338be90d5219fc09b813d10420a0459d475396965344584428196e255945bf85ed1796284476795710c1d04f613384b1027a53e45f48d3505b60b7c3548c71076e4c243a98290827b536c41090a122ce5bcc2278f3b0bda4cda09bc267096221944aa87f901eb1e14432885327262fa41698bd928ba208416c8f910a4620343e182dd100e03d47a7865504ba20ec2a68137027a1da41018671018600ea07ac86527261e144298be905a62f6440385672142517441082d91f22148c16e83e90d5634ec07a9167089e1da43388219102a2f64aa083911062153414082030076030c07b8eb71269550641d8545053125561338d3b0ace219425889552a8251743fc882127df536c32a883b072242849f78a2f155e2ce45988a7316662cb42248e76aa832194659545d8d521aac5f48cdf10a60b649e953ef9e9e08624aac82112a94f4e40a8f910bc925561338567214234ec8b3844f1a76159c4aa49919a765bcca6d8d3b0d562fa466f833710a620347c883e905ba1ebc3ea830d05220e449e98b1d15c22c5c2f68990a7a7216c508891b11c60d9c2f680d315d5459e59994f3165a39ac5714f3ba7a62c724aacb71164a2d3c1f5895516fd1fe6b38879517d51f7e79d8b6884cf208413342f3992a1f7c8b342e5a62a08ac14c8295065e097a134cb3116de2da457496dd16ae2c0c528810109f64d5c3fc8929102e580a133c4b104ce0b9413483ad05e64fbc5d18b77170a2eb4a5185ed10b239bc5088b671d9e33dc6ed806916ee17b431784ff09e22a7c52d83571b5a041457c865527ee3a745898547047e12ec43b8da30c2222dc34b80d6a7df12c4133826905ca0eb4179931527de2df491e8b81289f1ec45418abf147e2ccc6a38bcb07f20fec5088a0f1bb6320c4208b7f0eda1dd490b86fb113e2c141168def047e517436c89f1015621f29f7c4b104ce09a417282f321c643ee1d690fa9f1b3e345b450fba1f62da26c3c5f91b0d4c561129314a7031c2c1c750fb96622dbc51d8abb14fe2dcc63087b11422283c6ef8ddb190646dc9fb8b0314a237bc11f93570db243ea96cc7b12e050bce258826704d20b941d682f329221e9435c859d0df144062f693bea13b55bc578888f911e39225facb6f16362dccb6e8ae90f625504707495592aa2bca56ad2d915bd2556069839717e90b96850826904ce1b7c84e8b411746296c54f8adb16ee2e1459585ed15aa2eb4a5195052c3a318467a8e6f076e1b6c508901517522d9c6ef8cf70cfe383c034862f15f203dc0838105157219540268f3f05ca53fc0ee8954a13b099c2588ad5213a2cc48718b32a13b2b5484e8b7d247a2e0458e87b12b5d42761338ad5096242748718b6ea13b099c56a84b1213a438e2f6869526c605aa84ecb1b16e60fdc63087b1289e283c33f893321c63bfa74fc65527012b56134826709622b54696d0a10f061be437d8205139234b4732821915c62cc4a0694f3162a0e5c6344e6590d6473c19d853b102938a658d96dd15d231846f08e0e9a5b19546c54ad5967612c4133826910d62b541dc8d8b0caa34b419d82189a5b586433a86772ab234b437c90730f4a204c7bc830f0fa92b5610c886b06760edcb0c86750cee34b47898dff093e1be40c987a493932724297494384560ec498a48d78df6081470d452f8f061be437d955911ad11f61dd883a888353dc1cd8ae084d3099c258826916822e8c5bb8b8516aa17b42208e2912925bbc5088b671bbe33dc31784ff0a020d347358ee708fa2be458988711e9d11f62f68adb153e296c1a68e6b1dce399457c8b13072208ac7a7804d05321ffc687444184d22ddc5c285ed17462d5454f8a5b1682099c36f865f16560d1c71489491422283c80a8cf711c624cc34b80690db21b6c23e80b5220110fe1f583470bda075c06983a11d3e355469b8441087e245c48f8cbd1a3e394c4a18eed08f22efc18f90aa84d34654134971b0a5e2cc4a068b33165e496c59e452f8962099c1348ad52e3642749f7970d076614bab8dcad504d2099c25897192e36249c621927cae3712c41338ad52e2a4272b8cc7830df21becaac822d044a4f82b8ac6952e265c5464a8a03202e377c3c18ee7242e2c12b8bc0dd06ed5c5634a9713192a280c80b8ecf0f064cc49134ad584d25c5413384b1213a1a54b8995cf13fa317456a5715a81a573c5018cf724f9282e22496ee93931e0c37c86fb2ab208a410f93e08da323f44f3452f896214bc5c08b4707e2282c9fb8b048a5f1a542978b5124b62d0a297c5ed0d2a32545018a05140e3b3c6ef8ebd1d22394c682922709761bfc37c822b0eda530cb6884fb0bb24dd429789c90fd21b44b23831f29013f76aac8cff861202a43b4426984ce12c41348fdd19fe503495bd4f326c63e7267fc4b104ce09a47ee971507664adc0a797130d2a33fa95bd2b70ced5c56258826704d23f74b8693ef8d2a5c4c9f78c94ae271a545a385ed2bf74d8c6304fdd96622d14221885d1422377c7ee83b32abb4fdcafd4fdda2be2cc2134d583043255744388f4f2de65c3434a95cf04d2280c50488171d9e) (ReplayFast.packedGroup 6 0x2dd459f94c91ad154d606a86970c1d53b60ee849ca9932e0c2f68ba1291352243d8969ea96b3f9ca4d8be121560354307549b8ee6084c6135489970617b47ee8baf1a762eaa6b4c3571ad152165d782091731520622796e6a00f00e480352fb8bde4bea89bc023226d4c3e8d8930e82ef005c0bb53cb813a4f2a427c84f1e614f5639e93d4a7d7108c9f5546d8f2654daa25c3af290950463eb95629a83526c6a053fd8712041c08294b4a2c740848b1510987424422803d021200d4bee01192faa54f32749534d9ba042366a457c397115d3ade04e8eb6a26f408489b52eda0424bb29ebcd0527ad4fe651d96ca9eff3dfc03a539582de4e52015c0370055312e01c8c4a9e074ba47814177a82205da68cc5011a310c9e04f83269f3f11647cf53f3837654d2616c01518594f2e0109480909f213ca25534d80e64ff29a3c24527e54b8634b92e095b30d5c56c42498db6092289fc459227d3cde0398f36a6771874b1152fd80365222966c6810d912a261a38a88a0d335048344bd78d4e2f5a15cc335057149c61a395d6a48f16849fc444188ca11028bdc6a50c3d45ae04a93caa2cf18748bd5065896a4b3281ac2e125f93f761a38695248e3922697c3b51a5d3e5e8c584ce9ee7027404f84789e771e2c37d4f21a9da2ca275bc1cf1ee538ae0e786ca84931ecc124870e9ad3010c6b48b3e9be3112c3dd88609ad3010c13fc65f14ae2a6c5d08b7517062ca45a985ed068e0fac22189491422283c50a8cf711c624cc72989130db21b6caa992db227a448c80642678f061c5a09ec0af2229010e4108042826f2d0c58c916b15cd010e133813d27b204dc2588043041235a413f8df116722dbc5be926d16be2e4c79085d90bda217426483b3142238ac50a4df1826e099c09e93d9008612c41048d6927b209fc75b87b1179628446ed8bdf24e237c43a94f21826e099c09e93d9008609fc25882091af53ade5988b33165e29ac59b427f84fe2e7a6b4cd6902323adc7e980891672292c5478b6f164649b45af8b930bda2b6442e85d9099228447678ebd19ee481c3088531229a3c82044cfd301122db48328b5c9d6f3adc59342098f161be47ee86fa808704f409b82670962010c9ed832b04120ecc2de8be9109a212c1bb837501ba0b441108bd90eca0234ad242098962099c09e8043065614949ec8137041235ec59c8b3329e62cb457187b11e4a26f26bdc44f07de21745b78b7d142217b467b960a87df1ec45e58a111426285c6ef8ddb1d2222448648f3b147e2afc5418b4716f649dc1a68f3320c21b4c1f683ef1af6238a79dc7b1179628547298a1119ee532467b85ed1bb6377c3d88913204218bc1bf85011b0a450a104cb3d14a62a5c5cf8b7329f62e045a88af5172e1b4c0eb8949142228547678cf711c6394c7f3862f06a60d543678eed09fe21e49a5404384ce04f49ec8137096208243c586f90df6138410296a51b060afc32a952b141a1d943b487af0b8248942a7804304322cb457e8321137a317499d839f11ea09da6c1c78b0df21bec10284bb27b2316c79d8d832de6436488b87b1088651b279dcb31166653cc5968ae3162a034c1d08c971b2a263c33f8921268e45d26c1c78b0df21bec10284bb27b25bcc5e5844f14223cec767891b19ee550464b8ae507d6386a104c267027a4f6409b84b11b060afc10496609b07099c09e93d91ad335a480e47f5868e1fd4b568b469ad342848b3844f2de6217479d8a11142e17b447188910da643e262dccb316790cae3c58d150df50afe15f878b0df21bec270822917d2316a15fc3bb0caa01347a793d90b7a1aa43558be9109a212c195966b2d4a4d342a884330ed104f6410813c84ff2cf4a7d8b8116a22d8c22196ee827b2e7409b84b104ce04f44339035057e559413f8b3b179628446ef83b327ee5b3a403cddf076655745a2427f896204dc81a827f26e616f632a86751d0a16f215fcb3b026e04f413388672aca201c2278bcb0dbe2844507891b1bbe24cc6b48b4d16460fac56c92df1c360afc7cb4d6996fe04f41338867206a04dc22795651796284450b889121422e944aa880704fe17b4ab28bcb141e24cc5088ddf0cee053ca5483d107d2215c646818f2d9e3cfca9f49559bbe42845a28b1b12aa4b646c18d6916ae03dc73c503590422cec81a8267027a219c09b844f10ba284450b8cf711224c24ab88b4715d63cec93b943107d22c14b01c22b090555c6133813d10ce113c42e8a1119ee377c8648daf15e555066d78ae0a61353ec5c08dad15e940d64108267027a536c43381372aca2cec5e58a111bbe43245e58a11206a2dfa93bcb4715d60e6c8cc50c996d22d146c28ae8926b16543d3427f84ce04f409b867f109a24d4864882116760eccab28bcb14222dc47678377018a09fa864c935027a099c4258be909624324939c22d0df5432609e8267026e208433f8867167655948648b7116fe2f2c50a8e531422376c67b85ed12261b24810862f06fe17446d6914395e22bbcb4e8c0aa1932d4457a93431a9d3f4e5be808916f53ade59e83471fa51fd62218d4f0fea3cea659cb51088649da49ac26717d204f44258867026e12c449a8f7b29f125565a28b1b07265a9a49ac821100e28bc5578b39166229cc59b8b33165a111c58a4807aaca536c8508bcb21922842140d6e91421))) (q (q (ReplayFast.packedGroup 6 0x201e0218089168a2c6c4a48a1104fe159c4478b6d2222377c40390c8911f2d142218b731d6a1b7c4a48a1125b22d5c6bd8cb314a109fe5a2894914222ddc13f8b732b6e4b645ab8741100e457a13fc04304fe2db439d8b712e321e0c13386f90df6485c36284e109ae0894116924b038606e404580750766195406d814684ff2d145bb83f116d2252450789331906284451d8abb0cbe36fc42196df2232162c4518d67120e23345a283f11bbe110c53f8a3b18e60d34a40913d079e361c0f89356830f284407b8f4a8113022459f8ba117062dd40c3865f111e1b4c5cc8ba704fe3e24aae878b1a762884ad595a128c1223e0448b3f16ea2e0c2f68ba1291209fe0448b3f06ae09fa015c02b250111f63a4847c83f31ec442c80f59422428447140bb8bda23944bb8909141e503c4a48b428113061c32f80bb102e20640448a8f16de292c5be8b3901ea37dc5a683eb24da25249708a11141e33dc49989130c5e0f441e784ad224644f40fc900c81eb02245be8b6f1672205c1ab875917465b9484e8fe11c9232cc5018b5f1d9e33dc91385270c5d022640c83570da602246fb80f514e62ccc5178b31166e2ceca06901510b21ec459e873b1a5903d6369808914d203d45c08b850f623884b0440f5902e02243698a6906ae08645fa86db0db2206407a8cb311261d0c87180fb902e40045d640f586ae086407a8743111e296c54f8bad29462be47378859142240547678cf70d26578448984cf01f64042447c695111e4404625c7b115e92fd65b48b730f6221645088cf717ea57f2534c35718961d1c5344c4b9a760d5c449873b14d3270c10c48939736533caa383f7112527266e58e0e938721ac1db833b1f261b140e289c281eb2e6ca67888f15dd0226369881706ae02245998b2d166e03d45348b3c81eb1fe4ac18b4081133e24369835701ea3e2c10c80892bae2dec5bf8b850e861e2c79d843f81521d92044c35701ea086440b8e290da6272421f8cb301121d0c104953e811302245cb443f86ae086480e8c5b2bea1d0c5088a151d9e33dc7298d83193a46fc8108b4f087e2bca4e4c3570432205c71486d3139232cc22786d3102e312cb778b669393312c81840f58da6205c1ab89c90ff2536cb30874901e927261ab8e2904321d246cf8cb31da2272480b926317513b465cd94cf2d5d367e1ab901d2e1e367a714cb31168a2da410c96f3088632ccb778b569bef34e49ec94da9897205c1ab86952b9e3b447f08a03004e3b3c67b8c4b0c5d33164098ee9101902ee05d8a8f16de292c5be8b390bda0d1c662897111c623944d58a0f140631bca9a8df70eb2458c5d14df7a7b22e72662cb7d16de17b459c93c316990f2e7a78b5e8177061c1ab83cb198a38a45998a3f15062da45c087b110b25a7c5088a0f142617cc2f88ec31bb6320c74896c3170a34e469a8b7b0eda37dc6688cd90fc2364c2d480ba9c5333147148fdd203619be59e87b10bda2d04a0695bb10b219bc3a09362a0374f6459d4fdd9c5217b466283471fba406c9ec88e31422592280dc357043232cc8454fdd868e17b47ee93d912ee264c98494112d3d3f767ee94a32c3938a6662835716e61ec442c8a1125b22d5cabb8bf599660d5c5fa4cc59a76331459994f3166250346db8ae31fa649f480d8992998b0d5c7148cc4a1170d1c7ee96ca9fa70ee432a92aa9c530ee4435821906761d247c986c5038a53b2662c3571a7633147148b85040e5822714c3471fba296c56d8a9f15f233d48454cc59c522da221bc011002a33121e5c3cb086e2ccca798b3d165a29a63d88aaf145e0d142248393137a28446ef8cf721360e1c1c4862f12ab093412595ec8feb58545344437830e0f2c4aa95a506ae49dc10c87f5196610dc5c08fd3222208249b944378bda10da659c655009a1d347e486c5038606e479f4437886e57d23fac35719661ec43fa4cad8022005400989d68f9f1f3c6568db6a0632d5452d8adb170a2eb454f843f15f125561ab8b4516e6110cafa96f31422285c4488954998b004c4f749918726386c1b3820b20610f2e0c395a506ae26445998b4116622cb443287f9166e4fbc5718cc524fa2cbc4c984c91b8e26e41e553ef96622ccc432961f24ad33163fc874701ea4fba4c8c1872d5a56941ab8f8904321d244c8927710ca1fe47a7844f01ea3314a2e8b4f1282214442a83eb19be064c33d85bf0faa3ba44098313072611c293bcb55293e2e124c8c34706ae367c3fc821910ca113c3a480f5132221547ce83e91422285c47188910bda49dab65d53d16cd5ab6ad28b772d5a1fe6432873b0ff15ab61ab82190e9203d45b84bdb97e22f6ab38c7431075588e2cd85e6ab4b20f41ab95832b4a3f74aebc83d247a34c45a355a5868e197c5a28abb16d228ec69889492306110c33f858b0d36284450788e3190624cc2fc95012092053c6b3867b119a16fc0ac81a50d893f762f68fdcaae317dc27f8dc8aac70cd41148d2ea993138403a510391a644f26b4c54f220615420c3c04316ea2cfc5d08b83030e0d5c32f94c90da62e645d38d692aba20f43c58f3b290a086437c84e104522fa4a7a555d95362b5c52b8baf0d2a0fdc36d86d90da617b44228a0313fa281c7678cf71262394c913953517e221dc43e8879129e234436485811896133c31985cd227a45b4a8054c98086) (ReplayFast.packedGroup 6 0x2e8c0ed8c63190636746c6884483b7283caf340438176022407a83ad03f237dc40b80430da63e2413f8b8517362ea40ed8f8b294603ec42c874114224c547ba8cf7025a511436281c50372125454a8dad19662be20edc3ad03b509fe04480bb03f203d413f86d3102e19bc5998b310b062cda337c0431f1637dc7c48817270a19bc5c0923d16fe1ec4711876d144256acb4b8bb90eca159405490ac8cdf2fd42c1c0431f163e242c197010f6239bca9f90e329ca56e43b696968b071d04871427f811202ec0fc80f50da637dc40b827f281a2f7c59b427f811202ec0fc80f504fe1b4c6fb88170b061cec337923d2bf519be1d6873b0cde3f4cb8c96ff16c119be34a889326c60fa41fd8377018a183c4c28c631d9e347c4d58a03237e244c1bf91628b072dec227885d2dde28445ae8cf71fa636b4577427f8da60eb40218b7116da076e3c182670e761be4362971909c20714a2281da81eb07e46fb881700862c8c58a8b1d16365b1c07a8b2b164e1a5492d8b190e824d8c88b885883f307e45b78b7d0bda2ce481b95e683f307e41f7858304fe2ccc3378b3084ff0fbc2c1827f170a2ddc52d8adb294617b442c8d19142233dc6ed8069100e18ba13fc0430b063e2c1f78f8904fe2afc51f8a8316d22e0491e93010f62351c711834d18c22dec1fc83fb0eda1dd45088d6716fe238c84c969703d20304a27427f8086160c7c583ef1f1229a45fa85ed19021d043a195b904fe4dccb4b87b11cde1db4a724c818bda1a541a6906f19025b825facb7321f631843a08a1125b22d5a534cc732b6d160e1f780430b0653cc5a0940d14d22f7e598886b075a1cec41d936310b2217459d87af08761e0cb8c8d2d0a761be2534cb3316622d04a798d19155e28bc53987d7166e476c9c687471fa6216477c89c315c61eec4558afd020236b41228e5b132613fc9e0458380862f7c36285c70b72160c4358f8907de11942318d2d14d22e145bd8c611db6283c4058c83234d29a61f785830bda2fd45344d2d8e7621ac1d6880b0f2e5c2c3d24bf597be010c7c484630d8a171c2dc85c30b0621ac1d68d2d0e76270c41d8f9310160ce43cb8ef517e934b62c185ed1a5a1d1c1a688e511c237244718c6f12d227f401c964727ad34b62c18bdf00863e2423186c50b8e16e42e1886b075a270c41d8f9310160ce45fa8fd327d65a247644bf5a60e224c2cf83e92e1201d25efc58310d60fbc1d68043038a070c0dc8499093a0fa45ef8b85247a081c4224bdf8bda2f7c534d4ef14d23f4c57c4bdf867617b44498fd300a61a540a18845018a3562449c695108a280c4fe8a071d9e33dc62e8e531b3a244c365811b1f49160e1f780430b061b14b6e885d142233dc44995fd1fa63e32449c04311262db41338b7091272ddcb6e885d1422376c6ef834d16d2119476d89c314a20e3c31687108b072da443583ad038a06e424e96dd067621741a68a511422377c67b8ddb071e1f7c7e9956916ad0fbe69c93d92bc509feb5b8b0f29be5be2104c65515dd07e60218b15163a2c6c2f680f503f22c9a07ac2190e92270a05dc0890cbe02ec40b80f5151e2dbc5258acb16fa2ce45a68b2304122e7c8ca89491422283c50a8a171bbe33dc4998e531122244c31792dd25b612b4082827f17263ba4585941924ca21f41f6889e84ff1b5c937887d1ace23441f691708413159c8ca40f58176205c04486d304122ccc58a8b31166e2cec07a8b3d0f6239bc42c8b2f0e820cac5a0940d26c5082605d86d3102e010c0448bdf041209fc1f791110656249c5088ee92dd10fbe5bd8b972a425bbc5ae83ef0ea509fe369881704fe3edc5fa844f0b062d54b7790e30e825bd22c1c6d317ea21c42278819102e160c52d8adb153e4e6407d8d19257628443a0943f15f20e447a6420980862c6c44982192d8e2c9488882091966360a2c1c6db0db21b4c40b83f10d2a21145018a071d9e33dc7299227193a3674a0791bf12261b24056858320252f7e5ef856704fe34b47dbd5d7170934b63698bf50e7634b4b898b549a5b1b4c5fa873b1032205c6969217089e1cecb8a8a5b15b62a7c58989491a320e64768d43f142134b63b6878323062ea25facb9b2ace2d2a5efcb1b11261fe4b6340bb81762dbc5be8b391f6e2d3205dc08901762c545998b31165a2abc51794f301ea2cf43d8844910c2284467b8ddb122618bc280880789fe0a06609870e81eb2ccc5988aaf145e1f5c2b38b41281a3e749c68b370e764ada05dc089100e34b402180bb01ea2c745a38b812b1a28446ef8ee7160a3ba45ef40f59da202244038d2d01ea02ec5fa911106560a04ac64bf59da2022402188071a5a03d405d8f8b1f121d4c5fa928727563f74906876d2b425b227eed4111ba93b4604488071a5a03d405d8ed11dd30ec40218f89222208ac98a825f05224b2c1ba4ed18112010c4038d2d01ea02ec5fa8bdf97be0fbe65983ee97eb5634b5b8a0e817734b4021887111262fd405d83b31966195441d8741270a58b2714d10715dd37064c98d9f98c6320c4bb8dc12ced35ee70e8dec9a5b010c6968567163a03d6b4985ed01e934b65fa80bb196634b45aa94d1162534b6aeb8c738bda316e81b8c608177113c05d8b852d662d9a05dd5d7069a02ea5fad5d92e1a575c2f68a69869a4952449cb2b0d2a5c42447c76d1019)) (q (ReplayFast.packedGroup 6 0xd9c10b91330496036408c8d70931b2c6c5a292ad16e61fe45bb84010e76246c5b8887b8f06235a235c87b08d62aac5378a2b16462c7458d8b1716425b1c59385ed222e3a1c4c689ad25b6313a4c6c4ff0a0228ac555898c88d721ec76d846b17262d2c9f68a45142226f2522cb7b0bda2b1c5238f8d1725040e74786d30bda3a1c27f85011d863b3c67b8ddb29363f0ca5a95351226090c11f889f177e040c43e446b88d62d1c5a6887b16a23b6c86c86d30bda3a1c27f8501148a3a3a609c69703a7074c3654a45956628cc4c6ccf71bb65a8a235cedb10f629144c68a3f157e2a0c5be8b810da61ec460985d924261db43b8877308d63b0c6b28c9688d728444ef89ad08d61b3a64bc4c90bb21b4c7618ecf12363af46148e8d0a62082c27a968d0cfe1a5c85588571ace225c1f4887727fe011a609c87b131a3b6c6098a44987b1594a818c3c9827304c5088c968b7b1d3402686551ad216f264bcb811b6a2df261ed34113e1304e5c08b7d0f622a0c55f8a3f1d8623e448d8ddb2936304c582839f04220c847e1823f18aa09dc261963f17c2359c44b887700920d2c6fa4c1396fa2e046ed8cd104722d64130874d182601341dd8cb3052a0a5c2de82d717d1304e5418abf147e39dc575498d9db621ec5228d9b131a292c54792e118262c2c1cf8321187a36044d689df192e4b746c787b70f6a37da6c0c4c904223b0c76792f121e643941f48d80987b2c2c9708acb151e292c61e8a112b1937de3b987d9154a36a60e786ce992f28444ef8321256a21843f38da908961dcc7874c3d864208441cf85ed1d863b3c47c891b19ee3f0c95382770c5e03340698049112a225c93793fb09421baa609d2e1151e292c1308c130bb230f44d689df14224b7436781cf08d61edc3da8aa5063e1dcc6c7446b90c211ac3f34c3d899217b47618ecf1d7a33dc64b86110a6245340668047112a49bc43b820b1851304e5af8b9d057e3edc578498d9b361b4c76d85ed1bee263461e87b125c2304c4d69021189d30f664e8c6b19c5304e76188f919c6304c553839f21ed304e6ef86d30bda1ec47648e86931b1b4c76d85ed1b3637dc4c68c13135a1ec49708a6b204228dc6274c138bda3b0c75e8cf71bb6338cb238c3d12263364b4e8cd0931b1b4c76d85ed1b3637dc43d8a45182626b47c982bf0f624b848108c4f06fe26345114fdd9372318ca5a4fb7820226327c9c9df0da617b46fb9411238e4b845278c4e982714947618cf719c6304c15f89130f6217b467b86d31bb630f41308df70e1a3e4c7d2d021135e471a7c9cddb1cee450a609d411159e33dc4898ddb0da61c3427f8c0b0bda30f47618ce31825366e76d887b1b362c3c5cf8f9314224fd442e4f9384221b4c5698a531d86377c6ed86eb2a52130c7594d9b90f63b6c9708b9f0da62b4c52985ed04c23e4c4a289ad14222e946cd94df16c618bc26490971326265c4dc8c6312ce1b9c6148c970a5a0b2c8a44d9b90f62e7c6f88a9714a6291429293f510c21ee415f8af503ae27848c083fd1b350afe3a68cb3057d3e4e5698a530bda3e366ef8cf71dd318bc764c5011d913b6e43d8b6916de2db45b987b10da62d1455d8a3b137a28446ef8ddb19b254a4764c4ff1d670d14224839327f939de76788c7123644226fbc039006a00dc72d4a4590f629146accb2316424cd45954a4590f629145c28ba316ee2d5452d8a9f15b6528c5cd8bad0bda1b4c9708e87189e140427f8cf71bb63acc0344c738ada03ba627c6d30bda3a1c28089ad13be284496e8df1256a229c8d28d66948b21c4acf8695148a2e4c5a593ed14d338846ab4a458d2a29a45be8b4d173e495c6ab876f148a2bc45018b5f1e9e313a534ce031ab24c02295c52b199d21ee021887b10ca4be497b487b8fae3b246398e770fae29a42f68df70bda356443d4a6996de2db43698b45080229fc51d8a69068a34942248d8318421a6c50885f70bf2246c4c84ec9955628ac5918b1d16362c5c590953b165531ce6398b9a9d6f0e4c6ef8cf721364b7c1c495f10c5d31ce5d186d318e539de91e8e3b168d37de5a594cf1b2a355c5778a03140e3b3c67b8e53244e551c31786c909761d1c32a96e290f72d34ab78d57140627f4767920718ba32a49138bf110ba1324225887a9b1b217442c843b0f5e3f1a6c1c34508924cda6acc6951ab228cc53b8ab312f74e3442e8dc70bda3464369834511c6238422a89ad136e25ea6acc6950bda355c50189fd140e3b3c67b920718ba394c6828bf11be234b675b86ca8a87150c1b24c818ad647bcb444be3868a41ba43dc6950bda355c5018a071d9e33dc7298fe7244e32748df902110f62f8a639cb8517462ddc5aa8a5b153e2b6c2248393068a39da5face4f0022029421b80150026028ca2c89a3127e25fca9d49c7812205b433b867d0b26271c29586b907ca067c9ca8bdf0ae2006c15b4bdf8ada0acc0454a69968a38ec5bb4893a6022dea403c107020a2f0207ad5b1169502263a48b12808702240218b7517062e8459485ed000e201c3698b99174e03d45d786950cde4d8c4c9965b10b1201e0218b3f170631cc5ba466f8d2a318c641932f244d160e1d493f684ff2f945d341f984564c5405d40f58f16345419595b90e0102ee14c829505fe097a021c089017607e46fb80f5075a010c5b78b7d0eb2) (q (ReplayFast.packedGroup 6 0xf8415582b108c22694049808b27921f4c0708bf700e9271e98b84170aca2694b18816f138e19f451095aa93af010c4eb82312c8a0b7c16e95a907bd275e02183b1044e2694b18816f138e32ac1eb8a210d8a56ac49c8565262d271e3d68ccf18310f5e0b7944323ae19f41eb8565258126962b689a50f5a333c2cf9355041a269e7d486c4934b15b471794170612568473e48a588364f6c452898d90560dd24a7c08b08c12296452823105be56a4a1d48a5844e1ea65f48cf30f223dfa27ec7971e090c66038806f0f510ab6112946a8547010c0ad82a3063213f439d82ac8ab317b434a8dba855b21ec2ac801b044a307c03895970832059c4be83e1055a118404985712a25156643d85590ff121ee037822d183d1fe698b807502ce147a2acc7970df215643cb87f88ab3164426d859d0ab11fe62f686f90b22136c2ce934113d627b49e3936489fb0c64021815b05462dc42f684fd1dd61ca65088cf71f8113f643883b308d62ea45d28b710d2a1ca218cc04302b60a8c18c873b04ce26bc3c188050df6089411684fd2cae4c5c03a8e3f08c224e404580e1272913f6270856509b616749a089ef13da275c4d385ed14150c660ad80430d420a8c360965708761d643fc882f06322d145b98b0315d2332ca1843198bda0c6427e8b4d1b762bc227ec5ed09fa2d445aa87b1277d13f62f684fd1b76312a27ec5ed09fa36ec57a47f9a62e595c98c8377045a5aec4be80750562067c070846117be19ea3acc3b309411b063c68565061256ac71795a10ab619f40b796348d431d0c4a144fd8bda26f46dd925b141e2be457387410cdd128698b931906ee08b4073807488d71d047a643198bda21c43ac869516aa528c4de8a1119ee36b4ac48af90e820ecc7a642a393ea106c15f831910961aa43558be91d120a3498c816f26a220d465082a32b661c0a18cc41b19e632343cf87a102ce25f46508f69055a301c23042bf8f163a24123c70101821bea0adc15b163a2d1c5be846b048e48f45c28d570802280c48d82bf16fe1ec45c0873b10f50afe5c2923d14d1091e0ad846b00861fe45bf878b048e4a944268be9055654dcad4867107c5091e3c5917504ae30f4a0f415b88d60afc0ad8b23169a010c1238319131a2e8a18cc7af0ff255943c587630eca159415586a0848f091c5d1956f14d1091e3fc8b9f25c22b2c5478a4b0bda26f42248345072628445098a15142e3b3c48d8ddf19ee3a44729889121364b7c1c4862f25ba49ec082889f09fa091c18c887d0e0e12846d144fd9596292c44f862f151e2a9478784fd1dda1b2443e870708de1b023f2c34920251c1e33f847108ee0fa436387e510ad056e021846b02b6229415f894f16aa2c5c5598a330f5e17b436f87bb21b2424c5a7878304ce26bc40287630eca19bc05184bb132606945ef92270c5e02ac4c2870715720d24470494f857e11ac0ad894f0d2a17b44c691170e764d924c6c6951c75253e021846b02b622943d782bf0bda2caca51873b17523dd44d7878304ce201437d8bb90eca393c2738a0d138e32cc1a28e6b15f122963d787f92aca1e2c45287630eca556415582b317d9056e0ad8e8e914b1e2c3a08f3b0df21384a3486a1a83e58e2304d21b056d11a6222831908ed056e15f846b1d9e377c67b8ddb02b62acc5198b170bda244c6ae862f09e211a457f823f068a0e540838245020a0e1c22a8ab888d32d0c3a080f702022b9423486550ff247dc25d94e082b70afc23586a102b61f5c6ed8ddf0c122becb128399048a206494046098bda33dc6ae8b190e8218bc278891301ee5504234c3bb009a195479f91f70a9e079427080930bcd056e15f815b08d113fe27f95ca88d317b47678c9d1bb6377c1a283931e6611a4122928088d30d1455388a482b70afc67b940f08d60afc350804317e60f142f68cf7237e3b3c64e95351bb63af46ef86df0cbe0d1484d8f3308d219fc349815b0c2203143049647114b112475b46098776013465986550cee52a40a4415b9bb63ccc2f689a50c12133c809894f020a2294466815a88d3376c7998393068a1d0c2f68cf7237e3b3c64e8ddf0dbe182c5f884bb134a2914809809d231626344ed846918ba31249fe4bf3918e2fcc06983a11fe52fce7678c9d19ee377c2f68aa31dd1291643b894f20263e5c2eb8e5513c9269627f84a70e19263648d93b91c351a8615f85ed08d61a84593873b0ff22cac34a93be8d430afc67b8ddf1d9e17b42358c9d0d42269467b8ddf131926be39d8f5e91af1cec46b402b868a0e4c0158d82934b1fe45698ee8931b2b6c77448d789763d7c5d446a18d2a29a215fc46b16de263415f8a110f6226f45a242bf88d6263415f87b116dd0c7e0fe825e857f2dbc6ef8b4516360afc581839f14a20d1494042bf88d62dbc4c6891b25b22d5c46b87d716360afc5a28ae903ae0e8441e88c70dbe0c7c4d289af0d422aec51d9476935f29148c049a59c0e382c4a0431f968a2ba4463831f0d4304045f942bf857e2dc218fc83d168a2aec51d865f15d2075c4d7831f07fa018c4d286a10d96291670589a8863f2d1457481d7135e0e8413086df189e0c7c52249af8bae46044d787e091af1d045a28b1b16ee100442c8a0f19062f1c3b688d6989f1f8c7048478948b2aec51d8885117a228c4758cf71bbe246c1a283931c36) (ReplayFast.packedGroup 6 0x219c03388af109e10ec1dc85ed0e5225f2457c86700ce19fc20a8497093e10ec0e48e5912f9226e151815b27b2567c08186950bda226c5918b93173e0d143b7927f14aa264c4d58a0f14063b3c766489b8d2a226c5cb8b2715a62a5c529897a91371a543d88e0310b2291c5458b210b7b0d1480a41038546567c02183c517462cac5cd8a5b15b62a7c5d694a314d62d9c2b38af9020610dc5894567868a17b46d68993133632f446588ae886f32cc74e85bc8547056c0218d3905463c8c20783ad044a08b42b3873b10d644fc21b851f0ff205bc3cb8d430df2202c26d808f0fa910de39d883b045a089413389af0f0612ec2ac94bb10161ebc44d885914223b3c91389ef07ae10da44dc9eb07ae393a2b3c15b05460eb4021840f06ee3c8c1168d390ace2dc40ad8d3900860a8c791822d075a103c1bb85671752031434a8d9d130a3174b244567818a103c360965500ea1f3421d845b08b2067c2b38e4f086e1d5634a885d17de36722b3c56b0cf50a8e0ad82a31a72010c2b38b71173a2ea439d87551fa617b433789931f811d562f6866f132635745b045678e7634e413389af0f0612ec40286fb06e214bc50684fd09ae508c9a88755113610dc2b389ee91371e0c37d8a0d0eca1ebc68d92268eab393c4f5856788b639121b8c86b0e760cec732907310290dbe6db8af285470a8c5b8815b1a720a8c2f686df2aca21645088a0f1d9e33dc6418c9d237e2ea434a955f164a36741ad90148547010c0ad82a316de28ec55d812516362dcc5818a510f620e541a2885906de284422b84551bbe376c7cd823f2bda1c4a151c15b00861b04a118d390dbe0a8c5258a8f164655bc1a290152cc621721b7cde310b90a8e0ad846505460dbc21d80430d8259a21b7c6950bda2174b778a11141e28549b18ecf19ee320c7298741193a36744898a5516322d8c06a80d30eee226a151c5ed02b634e402186df1656296c56d8a9f175a528c1a28e6f10b22d9c50890151bbe33dc471867f0d261a5c0348dad0c5e1b6436d870b020a041c57c8ab910fa115444f83870576510c1ca8cb31625056e1518b7f05462d1c5be8b6915062afc51f815b00860dbc91e8b8506e22dec98086d30e2e159c582967507320914b3e8d251422283c6ef8c8325024de440d88a5113d159e5be8b7b16d22a0c55f8a3f078a0ec43aa85671c81229676788e30c160d441a78bfa8acf1b4c3bc877b1a4a28445078ecf190600bc422937907d2227c6b3894706ea23fc06282050ace184c47184c31581159e4608ddf0892206c2f8887d04960e3c94088b307360a8403e810886e30a8c021815b06de2d1c3508b050732112429e873b04ce26bc3c1871713ea21ec37d945902da15644f883d713ae0dc44f6455989b638fcb2b453d96fa09145c0885d0f6228446ef8ddb1c720e1a1b7c567057e229415f8567138d0a8e1b78b710546056c29e85670fae0dbc5ce8ba912720ecc2ac8a4f159e4e34775455996962e6c2ac8aee9273536c5ca893917521a544208a031d863b3c6ce80c51c9a0de249ccb950bda536c5d487790ef61a545a78a4f159e367c6e3938d132626ac6f890070c5d14f61b782a302b624e429e804302b6106c4d380170d562fa4110828c934f0a8c29e815b0086106c1b78b95002e536c679876d1dfa0a3410281ff263a10ec674897c8a7b0dbc151815b0a7a24e6a8f959f127258b434a89a5908227f462e958c9273567ca6d89392b1a0ec42f68a0f1b3e2ea249cd6072b3d14f6021815b08360dbc29e816f26a2147c7b482d1131a214a29ec04302b6106c1b782a312722dc429e8167051a5914118931d05be10ec67988530cfe20ac53680c51b3a261462e897daaca218229ec51f07ca01cc03796450a7924e6021841b0906089c5f487f90a3e33cc2cf859502da19d44d38f8686df010c0ad897d06de1c5e15989f5295a1f04009816d07ca411498b436f82b625f42b382a3008627d450589a502de1c5c4a7809313ae27b4070893910560dbc41796a107c20cf4a7e93c8927327d438b809302de275c4f680e1018a4c641ba80730aca0fa4a5793410f5e19fc49c8b6f168a2db46ea8b02948b17b46904a0b8086056c4be89f50ace0ec43aa89a502de1c5c04989d707ae27b42419319018a06741f487870aca52bcb2587af0cfe24e45a28b77137b389c69249399b3a26147678c5d140626f238bc16f08c20044a5f83e1206a1c5a1ebc16f0126275c4f6837326a224e41eb49ed82de030c7d3939493af037408580c2934b010c0ad897d13ea159c15187d7134a15b44eb89ed012608342f680ef0cfe2d145bb89391a4a0fa471349f58f860ac4a5649ed8ada056c4be85670086275c049820d01de19fc49c83e9262e2fdc2ce87af14c613c4317899319ee320c50889bd908a26f45aa49d7802a1184b4480712cad2696046808f01162fd21b7c16f262e0dbc2b280c31f4e19f24a7d64504620b749a847a988361ea4b50943b011a253a4bec2a30086056c4d282b312fa4b4410189d704ba0c2c1868cf093af010c2418417083240d45f28f8b288525f6021815b054626944e382b3043a08847d7897d0eda333c2ca8c1b0f5e3e2c33c816d223e3cac1f4962d1c42210a4e3c2b3002e106c98e91cd07ca059c5e7828d2b523eba4d2c04302b622944eb89c706ea0dec1d996bb07ca))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1daa704c3b12d0d381e5a68ae5168e2d0c6f18afe9c0b585c59c4df7a45e45ea6fac0c50251378e27d8245073a04049d68d7e9b6b307483a822f00e6139a536d45314d9366e3e5876a9b032dfc9d18a449ae306640f14d6f8b32179a6b4cddf0545359671388589ac759141f246098c120f9a6afc2ab0f121d926a9c721101d350e04a809308c134e615383e49a6b260c9ca47d1861e1f42690c81f0085346e28b8bc499db357c58e4ce990ce019a671c345164132fe224852e99671d341dd8cec995713ec8684c4b989654b264bcbbd15f132062b085a298e72e8c5aa8b2b1626528c2088345189f09142974c4bab622d32624c449068a09143d8852e988b2dec5ae8b932c022c2261ecf3910b930661588cf098170cf416782d907bd301e16f82348eff2cdc59c8b3d1c062d02196c32d0efd2fee0cb849e97ef0aac904876897eb014414c4bf394fe1be42ca80749127224c5be4bdf868a4eda5decaf115ea380c5774ac1a6d64fd42248ac081eb03d45a64ac19c062d2a53fc6ff05be1be2534c345072610da51dca3b02da475c731808a947702440498c7294632e8c5898b9b294633d46b14a2180e201bc3d64a0b949e2a4c56788a893eb291c5458ac7115127c60268d2f052e27cc0fe940107bd27b612f82968e53219c39449d7938e37847ce49c796822d547738b129307260c1f249c397462cac5aa8cbf1625269e40a880b06060cf24becb4315ca2bfc5a58b1712f70d14518494f846a02ea49cd1c719c6418436985d91ce637b42648c29058e14c436782e90d2e098c9e58f18911f153c2a685970bcd213eb698b3c8ff32d2c7738b088d832cb457e8dd5166d156607b853d8712413ca9944efabd20f5a26dd19915c10f5e630953310c107e63a183b103f1010e410804284cf55941338a111bb60f5a208c39307322bea1ebccd717390a8e1c98d6e84cf532c4be415b9c4e5632081c59f09dd010e081815b0086099c15183d7163a2dfc79187170822253c4f8964504621e245ec43d782062dfc081815b054634ec5c287d716fa099c5bd86d316d22a0c2328043068a104458282112cf60e5412283a506df23dc4e28a0f04de302c1218ef90f720c9a151c10304ce2dec5be815b26024f645bf42678206056c0218d3905463c8c20783ad044a08b41b7873b10d644fc133851f0ff205bc3cb89f109b61be2133c22d044a099c4d7878328b215641eb808a86df040c0ad804305462dfc78f8b050d82595c3ac843b15d60e7429e42a38206056c5b4804305460dbc5bf452f9bc6216a21bd0a510890dc68ee8d5e86df1cec13389af0f060dc440286fb0a5e516450684fd08b605b463b42a396fe34e45c286c12cd210ec22d845910ba5164507856b190629543b68a212ae5040e1b7815b075a010c2078377018a040c69d886b05462dbc5d1956f1b3a1d54631843b13560fbe922849885470dbc0ad83ad0086103c1bb8f2302060a8c1f7812516da2c0cb2286d307ca0f7cb5d843b1fa621745ab8a1109f6376c6bf43ef8bda0dbc0ad83ad0086103c1bb80c5020621ac89f8f23054634ec21b884f07ca0f7cb5d843b1fa61d541f7484f9aa6591221bc5ed075a103c1bb80c51e4634ec42783ef0d2a10dc6ce9645130a0f7c62e8dc287df2e6c1f78b66909f0eb420783771e463f4cb5d83e5082259121f7c6d319c90dbe4bd8b9d12f6056c0818d3b0546010c1e28b7107de213c34a87d71b8e223c7e9836f1271213e4278b2092f70a8c0ad81031a761f5c4bd89a6882334ec435833b0e920edc4e196191902510c33b807300de1e24208816d100a205424f80850bca4f140f0484f8d2a21ac5238a8b109e0d1419d8749202a38149c549a7951e2b2c5b78b2317262e8cab785ed068a49fc49289931356283c48990ed10b23be442e83811eed25ee08182a302b634ec021897b14762aec53f812516362db45bb8b030da60e541a289a71fa65a6c49289291bbe26e46078a111d7627e46f78ef92081269e1a283950da629fc55d8a3b16ae55c427d8eaf2b8235fc9fc89c5181e376c22b89b914263aec4fc904110b125ee08182a302b634ec02183c507de10dc42786951b8e1b4c2f687d7111e3f4c49c83451b6e23844718aa314ce26144fe93d692732aac53795411183264c67b8c6319064f5a447c69514f62c6455b8a3712f5213e34a85ed148e2a2c5638b2116120d141ca8d19202a36dc42c8ef915de1eec4558fd32a8e55e44cd892d247510de69d886b0fae0cec3a483b71386586460293551902510c33b80730f1210440b696552ba22034402958f087625fc49f87af271a21821f7c5ed10d62cac5cd8a5b0da6213c7e98b672b1213244c994c71d2e26e419d87490f5e223c37341038206056c1d68043081e0ddc06282a307de10dc44dd59f17262e7c5d1956f0ede2ef46ce44378546056c08183ef2b3e0eb4021840f06ee03141ab8465078a10dc34a8d9d130a318c7678c5d1a3e26ac501889b10821de45018695108a2104489902106fe3aeca05489ba7da216221bc15b02060fbc151959f075a010c20783771e462e6ca5196fb113610dcb228b1307be091421d93e4913717b4b5d8af9179a36b421d8c44909f2b6c2b38af88e53213c03341038546226c394951f2b3e040c34a88afac6e2102394c89b16e2056c021886700ce34d45f482db1136) (ReplayFast.packedGroup 6 0x1254269828f06fa1522287c8530b421aca147c0ef021e043431f8cbb0e9a001c099853902e60ed4026850f065e0c2c14782b9043a01d401e84d30ac64a12287cf4708c6143c20783e505560acc03a803d09a6223229cc3b501ce12c60ef8f8086fb544425c858f0b6a15ca085ccbb0e8a1d3431f874b2a5d03be09980ef01d61894914859d2b2103be31f8cbb0e9a001c09980f7076a0134077932d03922dd45c78b831fae36e451a40ef99761d343a294a90e9618fc09983b5009a024c048810b038207740e18f81018a039c95a807306fa13c429a85390a4612dc00d8a250b42006c5ba84b101de328435844b18cfe12c47df860f130a31749f08fa2944b070495a8073012252a451285a30eda390c3d18bcd056a1dac3d7927721f62dd293bc9851d9e30bc5018cc919ad390e5e78ba686fb070495a874d01ee0df405e84d30a92172c2cc858f1c850df60e092b50e9a1d143a580f706fa15242e58e850b32390e5128e42a1f73efc93b860e9c872dd45c78b83146a390c966437d9c7a006c07b84331a7a2894b3c83e906f93efe2f785ed16f138f610e8425298132ee31f8133076a013465d8093021e077417293a11f7e006c71e4fbf82660ed465d81dd1f02039c06293a1021e18fc02682e501264c9c0dd81c1017a3efc05d854d044e0dcc27884b700ea22c42cc859b07c233fc42b94db2b3e224c2f68a4521f6503265dc1350c7e04cc1da804d01d60374073812f197602f47df854d0a16045a65dc01b043a4c5465d8013022e143c6d84fbf817a134ca228075066a3efa31fc133076a013439c92ad256e3d1c288863f01ba208c08b52b78e720ed402692330266042c0e081dd01163e0428680e70a9e15342cb92b5a88a5ad403a52ad84aa0cbc14b52978a2217742a5437da52e2eba099c37d0e7204cc09a5297a52e280c67b8b8f254b28d45c152978dfa21121bec04d076a04cc9538655254a4a5c1be84252a5d4a9e3a282e4a54b0cec3a58d2f252f08ac0998655076a3474a97874b026949de37e868117213efe4f68e9f812a02441978297010e125231fc3b5009a3e042a7854d03be165c13fd445290601d209ac3b5009a0ddc09a8297091e12347a78f810c9620941da8377009a04d414b848d0286123c7a7832f06f20874ac8827f1e8e042c93b803c84ff144439287c9174d04d61da8379043a0ddc20795911a3a013413c81351d3e3e0413f82550e3e1c8ca499297250e118c042849d0bba21b42a5859f1f7d09fe1da8379043a4a9209ac3b506f209e410e83772b2201340ee84911e9e04d40a4864b104a0ed41bb849108463d3c210840f02261c7c13f4135809a04d431f82550e4602142ee854e8c7f097c04a830d1e8a223c31f85230032045a952c3b506ee1084207811308463a7c12f830d04fd4a5e1da804d007a5bdc78a848d052d4a1e08581dd1e2949de2869492a4db1cac37c522f998603b4038922f246220dc1bb526b9c8618c2932c3ad1f79495e3a092558c9e449a925c0ed0766194ca01814ca48b0cf417e830107bd41ce91e86f9012a0c0c839880aa47b1be47c8881520e714ec8395225884a219c4294a418422222c52080cd01aa49aa90ec81b06a20d3c31992a11571485e1bb931901da0b7c03a402d83d60ba4161824f005a0c8a865c4010892355ca2090cb141148366ef9440a3ef2cfc5448b28a3df4824380822d044a4f842c98074826304c4320511b8356446a766c72d1d99457e8af8b74a3bb0e6c57b4a918f122a4440651db8e5a485a8ecc229183d475e3ba92969ad707746b551b18e7a1792146d59705192b1656280d6a34f12ec30a51a59f1e43e22a1cc63197a150c3055195a362584498747b38f665a3a8c9c31f1a5d461e0ac83d2945b00e401a8a2d150545c690184cea2bf2d942648b98a293303c66a51438f064cc289fcc1f045201d2888c3850e210fb67429478879b0fb423882bd07994426b32907117c20fb42384ff78f163fdc79d5101a20e2b7a87dc34d1b913ce62ec84f71b1e3ce436750f792b2140a755c8551d562142871c36715f504e624d8139092d42ee3988006a1572aac87b8aa6a14b31545cd417180ea3f840b84cd79736335c5d1509d8a46151a84bc7452869424e3958a7e92cb0ed44b2508bad32466a822c2250e0141065d68b2707ee2cf2764cec9167140de90e83e08b0f161c2c086c8a063143425c501d809e152a80dc07109be461a310c6510c41405e2458491265940465978b371cea2cca806c0a92b15401e6af9672a00308b485d4ff39b0e25da7f0c6a50f2659027dbc6d92ae13ebe07695549f2f206c1e84f93a33e13a43b3859705fa203a7c6c337044e0a626d3c5cb1b4d3e1e73a8b949eff014c0a14f7784461bea7a6cc8d00ea215c16e86fa9e73073c8384eed81d60df2774c33705320b7c4074edb973a2dfc5b0960116193b361d793f69d932c8c1fb8ba29d573bf48ec4e9d866a125413d82e28de31bc40604e8f81ca105a68dcd1b00293a260ee8eaa9d0f508c1ef4e7d83aa11ca20bd55b082e0b441f24e39975a38e45a84e779ca24cb2732d225111d29a62008a689cab03148c94e5183c6065c0cd86229c9b1b4c1a28d7f04225bf2722c0df0c4938fe5018c8319ee39447dd4e3995ea2e0459e8cb5996a3eaa713c76f1b1d38865a08b5515f2571c5954e0ba33e)) (q (ReplayFast.packedGroup 6 0x21142bf817f2815261e69284491ad22842446c0c50c4619fc86e472189de284450b8ddb11221ff422791a50e422c847458b268ffb2cf459b8cd916711c863fe84ef142e2244508891b2142113c8d2872116963a2c5a847fd95e22bbc57a8ae3089e3a2a390c3a120f91c7e3428d7b1e791c263298e448c7f1dc46fd45dd92c2347c86d45b984221dbc90844f989ea13e45e042c3868a26dc4e08bd111fa24847cd8273023a0da20e9c68703a5085661387e31b260b0c13182148b372db43408b868abb1bf45c8868116ed14e6937877c8a6f100451344d3a46e4cac249d03528710fb62788d6c86fb48e4075884d2462137c31442e596662c547ae8ae28387070c362410daac65322079c04d076a4ab408686510c9603ca086c54f2d721434a2d40f381e601341da92ad007a043411a808503ba0b9419a8d2f05ba127a172c03d021a01341da92ad046a021422d82b5038207740a180c5037a07140798f4f007e1c8c38f83ed0ed619f47d18a111d9e04d211ac297052a0cd411a410daac603cc7a79685009a0a3c1da92ad08c607740e081c5037a050c062808b01b601d414384e10a9613c4270926d17e648242d08679021a283c7d1410d98c63e8c87d8a1116d22dac67b899481e700fc02683b5255a00f42428487052e34bc04296b903821954328814310da03cc11a8287021a5bdc147c50d09ae152a143c075191a3c12079c06f045203cc9f387230a9504d65ba8fd71f7e183a01fc04d076a4ab401e833b294234bc129808503ba00fc09a806f05be0b4416e82291d3a127cb5c81c110d219443258143018a03cc9f382870e4214dc77442878d72152c2e5843b279221745088a151d9e394c14390fb16ed0a1e37e86c8826b013401e833b076a52846978253007e077403a8235021a5bdc28684d70a9604d46b5849f038206740a141358ffa49b2086c3b501b64a1a01fc07100e6178c11a84e10f4a354c2a5403d876a013401e8287021a1ce49569233051e01d409a833b294234bc172808503ba050c06e803f0a1a5bda172c5e3252e1f142cf880e826b043439c82e501ba04d2172c287051e01d408683b5009a1ce491980ef0caa0df4172850d13d10df626989e885cb04341da804d0e7248cc077865513d203bc026810d0e72194463283ed20610a3e0868739051d0436077864b0caa2092085c04d076a042c06292a701de195401e86511e2a072409a874b000e043213fcb7717221a04365410d97562dd45c78baf17321dbc7eb913b1e79042e1da804d254e00f402683b5021607240a180dd01de195408684f12a5e0a1c1da833b0e964f1401f8d2f00365bda086c0ef0c96194432a810c821703bc32586510caa042c278810d97062dd45d786951489042e143827f02160254077864b0ca219541da804d254e0432143c03d076a039c0ef8f1484ff0ed402692a7012203bc32586510caa04360868133067654ba099c3b5009a464c14b410b81de192c3288655076a013408580dd00224a9c13f832f02660436003810c82670a5c673952f0bc6203c2cf854a821701341da813301de19540858287000e00fc1728085198e30b2172c03d009a0ed40a1832f1d3e0dcc697428781de192c3288655021900fe1da804d1f1a00fc03a410b809a0ed409980ef0c96194432a813b254e09fc086864b0d8a194432a804d000e00fc1f6963109a619d42cc854a807f0ed4026833b0bc64f142a584d3007d03be01e83b5009a052429c8965018a03ac06e81c903ba03bc085828702660df4172859b0aba010c00384928b370b94143803d12ca077402683b5029203ac39c8ecd255a00546d8455d8aba124e993854d111e165c7c6807485cb00f402683b502920374085896503ba0a1c099837d01de072407580c50a72010428684b709260b942aec74d02190b9601e8965009a0ed40a480dd0a7203ac077810b050e0774099837d0082143425b8015065e13c4062932701760a5c172822719ce0c1403a859b0bc61d9c6c0959e8927010c00386751d264c9a1bec6410a1658aa143c10b007a1c241be810b009a0ed401e814901d614e41438043000e124c19a80750bba1574863855089270df401e804d076a05240758043000e037429c82971a5e07f401f82270a12524c03a437d8a72013439c85110a9e177403a828f844e0cd46974287812a00f44b281dd076a0134143874d1e9e405c24991cd13d90a1e077803d12ca072402683b5029203ac062810d96ea3f5c4c390fa821703bc01e804d076a0524075810b1f92170c2dc87450e961ce43a680070a9212ec5d08bab16ea2ebc5cc8fd72b31042e01e896503ba01341da814901ba1b1409995f3009a0ed401e896503ba04cc362853902160432099c21d28de004a086c04d076a00f40a480dd01d6208c086874d13d104361728db082171b1400d882310421b0c00380bb29265582077c0ef007a01341da814901ba03ac29c8e3d257a25940ee8509002a0cbc212810b010e121c6598f6f174d042e01e8965009a0ed40a480dd01d614e471e92bd03ba142400a832f0a161434212813910ce2092077c04d076a00f40a480dd01d614e471e92bd084a03bcb41807481df134c2a685490e961774b11859910ad00f61da804d026618fc65d87450e9a001c0779499021a14e408584251c7a00f42858d1d06ea04bc113828700ea) (ReplayFast.packedGroup 6 0x3e647274085802a004c00884e7006232b43a3803b0082193c2a684e313c6028c2a785cb28b202146928a11142a33dc7298e5d143a1b244d989eb0cfe29c443292f727bd139ea2c8013002a00440188cad13c6028c4f784e70caa201c4d944e78026005400889ef008200ec0188cad0e8e278c051854f103e172c02190190d023a82042c031195a1d1c00980150022010401d808509ce267ca2c899d136619547a78cb31012153a4cfc031195a004c00a801100823d1c411864900861b0c320499d8026005400884e713de278c051880782024e2448944e7802600540088041007600c4656874713c6028c32788210a9e172c22482ed270e26ca176c747103e3f0a018c9e3002a004c008803b09ce20846da89b30ca600c4817899e8063139c6da89b30ca60044009801510425164633958f103e029427d873b13c6028c2248245006230446bf899d139a24b496f915b176613943ac4031848a0e6427d8015002600444bf893f0062205c40c86db0db24a04542892912561e0c47d8c0f12121bec38986331fb2081417688069b6b20846da945898cf2084a2c8c67136636d64f18e9f0145319e36f84e713c6028c00a8013002200ec329882118ce21947278d251b6a40be1dd8e769b6b0044009801509ce20844f180a30076451c53890e122b5319e0088013002a139c329882128b21b7c4f180a30076207c05284fb08fa451c53883991c9a456a60ec5ef18cd139e00a80130022139c690899889cf0054009801109ce268c4f784c913c6028c4a1c5ef0d02319a273c52509ce26bc54244e78026005400889ef103e010c80c89e3183a456c39d894309ce393c34585ef014612ec633c60b1a522612273c73b10ca1e5437c84e70b2e01cc4d34c1d80260054008881f008640644f78c1d0cfe1a2c4f5886523e130760098015002230744f588650f2a21445428d3f135d30760098015002227bc40f8043203217bc39d89e30146100460e8a85040a26bc70d84bb18cd29b64e58a019212436a4f1c085002a004c008803b18ea451c6da915b103e278c3a3873b195a268c500882128b1280605286d3048a0054009801109f633544e5890921b62664021962f1366378c40d8d7293c7021400a8013002200ec63a8db522b60eb440f80a5228e2084a2c8a6d195a40bc19c8a01008650147de86c500ea19d42b289e2940332b427d82452032436c4cb8c0f19aa1c4cac78a850f5e1e0c4d7876314025562536c085002a004c008803b18ea36d48ad882128b20eb4435883b257a393c40f8fd30c9e26cc4f78a6d0086339c6d691938cde264a817c085002a004c008803b18ea36d48ad882128b20eb4435883b103e02948a384fb205e272c48490db1332010c3298fbb136540be1228cd50e26563c54287af0f06203263ac74918e936d61ab8013002a40bc6909019232646949198db52b1d48cea2c8cad0026005400889ef0d02371c40f80a4a34b464c6568013002a004481789ef1a4240642f7914706ae00ec7a391a51346497c4d983b90c9a53fa8d2c013002a36d639d8db4a32740bc69090190026005400889ef1fa61b0c4d9868100da5164324962aa05f451c1ca8013002a0044020803b103e20840529459048a40bc65687471fa6193c2a69257136612ec4d1821105863152817c39510d613ec51489b30772194c41d8e4d0e76563a7ccd15b0a6f11241c983450a6d37661f58dd893af01bc15593e8938721a47cc445fa83e45d2044cba313ae284467b8ddb13862d9c4108b852b1213ec40b845f1afe02224e1c8211385275e6928b5488bf40bc40b8b8516aa349450a8e531422376c774865308921c144e18b6709f635fc9de8b1301ee0eec4eb862308be051a4ebc5f71036376c6ef891b15b6296c06280e901d62cac1c98eb306d21ee41028e75183e2e6a4e1cee90ca6275c4e18f4f10e21d347e1c653009a3d3c1dd8e77012602449938809278a0c7e18f829893872d5495789c293af03ac3128fc3103e2e8c1d980eb09aa137c4f5923906f24c5c10e89d69f870ecc075931f0e1248e41bc859d03424352774cee917092f761cf83210422112469283451bca2844a1e823d1d86246c47183fd07fe3f0c1b486d517b93c7621d8f1ca23f4bec42c50dda91a18922dbc5b70929431e07692f2a0fb16741bd95970c3a1aca80bc34d202e2c148578b7ca02f0d347359101215e2bc24e9c5c50a9d26d681a81a10e02167425a89b500e91df681a87008a730ea4b4340059906318c2f78a1b1082182c16681890b12359c4428063117a255c4e9877d000a035c1ad853912ed001600280b126d91df663185ef0c161624264877c9faf02bc8f64fbf8f624f3c74c4fa38e76362a7acc59d0d6d3c269089266863b0c744c94ee99dd22be24d8cb471362331a782c9a114062844332866722c627a2774ce9f16a92a6654c8b849d3f3a7c6924ecd9a4a37846c24e9f9422377c67b8e9d9eb22ac2749c6851aa630f2745cb711c8b1a045c54e4390ca4bdc20d885319be565c71ec1951ac537ee42e8c4311b136c61f283df037a447a6c0c43b07be35b2673cce71f7e2da26b6c44f2a6535a65b384c91735354e2248b4899cf3efc7844cc795d636cc5a34cbb968a075c574415d82ba5532513d4a310b1289698b84df28f527b650189a118c228cc55986850bea199c33289e99082))) (q (q (ReplayFast.packedGroup 6 0xbe642c82f910b92fae1da8ca29347240443c81552229251e3a28ce0906f17643428eca906b17d463f47678f16179e42886f90b3a2faa1ebcb6315ea3d3c587426596920994583428d9bbe238c3698ff484cf2dec5a58e29166d00460088705051a03b43b380732472179c13383752b8a0b7c0278853104e4c9a133c705051a03b43b380730bce4c2c417932680231c1414680ed0ece039491c809707ae00448e6804f04420dd41d688350c3a099c415885284cf1c143b68793172a099c7888836906b1c1442a8857106a1db43c98b9504ce3d2441bc70509de55945088a130d82377c74887e12da11d9e7778075150a215a1ebc705051a03b491c84d50a12187c77783d706ea571416f804f10a6209c2a643d789aa025c1d6930b0a9a3c9c41a85cb10a63dbc3b68ba5282238cc1eb428da472025c1bb837b1fda188c312930b1dde1abc26a934d044220d40088e6501e3024c0ba9706812f106c633886710ca025c00b801901e21c146568767051a03944108377128e4c2c41a883700e6189474784e902d2399404a8460851b32b43b3843b18ce268c07887050f5221944338c2d05190e162648ae6851b20841c2828c995b03c438287a9012e006400b8c6710ca219c616841b2c0633e40278821195a260c1f08dc522ea1e2c413882908c21be40498e651a7d32b6633841b012e02fc6564dc588360f9428f806f1b8903c641080f09b8b01cc16a86b319e503c60788fee851b2de45b486812512331a078cc6710ce0a3467c80f120d533e604b8c670836039470a8377045a20dc777862281e3106c6168c67012e1ea40558865078a33e41bb96bb07c210ec078428d98ce1ea404b886510ce30b420d89a30ece10ec14647a9812e006400b8c6710ce34846598c05268246343d490b28ecf025c00b841b194202fc79b8946851b02ac1e2828d01e3339c0788aed100e2daa146c019002e039470a8377128e20dc03982df05a2105c3118db102d219fc23080950ade1d9c009caf300262e2a078c85d1422283c50a8cf7129a394c31786310fbe4b6c34092cd1c56199c33286cb0b52055c25481d711a22bd44ae8ded0a09025e6338865185a106c0788cf30eda025c14689a319f20dd41bb96bb07c210ec6908205103e2084419838516f6569c692438590660e146dacb6b16e61f7c3d88030870b201c5778aed15ea3ad436993390f620e14018483390662bc267cc82b18cd20ce5be880716dd0a3614680f119e61e843c5841b012e319c61696bb0a3e20ac095428d883632b4633409781e233cc633841b012e32343cf80ed242e287c41b86f70c51025e14680f119e633e404b8c6719e6219441987a7150b167c30f4833950a2f3a182c0ed179d025e633886510ce025c616841b106e20cc3278375242e01440ff96450f220adc182829699f3319c0788cf310ce106c98e83e5037a20ac1bb921725c616542cf867525fe3e24230498d8c3e188c2cf87cc851b03c46798c67083601cc415921681e3319c616841b109632cc95f80f11dde0b444c640f1851a07fc16880f1033e32b6415837681e303c403a8377128e167441a86f898cf106c42a8cad18ce32ce3528d20995b106c42988550b42267400b8c931ede01d47b480bf2699324e03792b898cf106c42988550b42267495f82d51dde01d4146819f03fe251a616c41b076648dc1ba83771a42039c06e89e305a201d461688530b422152616c41b07660ddc07392371a4203744f1837503fe0b444338c1101220adc5e7801100ea024c43285631d061d8a608c173130611841f04011811e0234045801093c7106c4f149b39c6e2df24d1c86510ce106c4d183b3246e0ddc6908b45018a2d2434085ef103e43646f349a390ce268c4d98b48950b03b431149e3a84e4c724d1c41b10ce21945a889a30d4a33cc4f1922f219d278e3528cf310ce3fb407690ce9367219c57289e313663d4a4f1c86710ca42fc42c49b3942233dc72e49a3969634845a28b490d0217bc4d18b4313661b242e589e3130a27be62e894b20f527aeb22837493c7182c30784bb018a0ddc9858835106e15424d9c5ef0d0226ac4d4894d18ba41ea4d1c681133f37b467c8ed8933b106c4298855188e32343d081952b2e089428f48cb875a2d0c57283b115fe01141c894d7168e265c4cd810111f6232c09480c5133a287c1028273048a41aa4ced4d7133624b45728b470202413c5964999965e2d648838ae692ff161c305493f802252c2404c78b1fa1139e63190f0850343b40b8caa90d95029639992b08147091442d852f142220649c74041868e324a01dcdc50e2500c68218a34802b17d473740138bea36ea008c01300220054018801d103e02943d8881f014a028c656870510b22844761803b1bb605c201dc82128b200c400980150022010401d88170bda17d44f789990c9e223c3a089a3185a37f48bd41719042516427f80a30026004400a897f127e216468c8a1119ee18c41408cad104251640188013002a0044020803b0da6563c3a0888f0caa36b44d940a3904251640098011002a00c400e881f1f7e0292042cecf245500c64108013002a0044020803b006232b43a389e30146516436284e70c9e153423084df010a2664728880902e255aa404c0150026004401d8f470c3a4b3c74f89b282e3004433b862303220314a8581712cae) (ReplayFast.packedGroup 6 0x3dc4a68e530cca37b42a98b57263651b440f874d009a195479f894f0292065c14347cfa5c228445078a151d9e33dc4a68e531b462fc461591ed0cca4b743e743d99a4219fc32483cb0d622194673834507b2290c5618b49171a2de41c992e1089240246318cbd1b4634945088a15142e377c67b8e53112218bc6158ded25ba1b2493d85a91d66519428243d99a4219fc32483cb0d622194673811912e6264c4d58a0f159218c436580f703923cfc69283d916a12b266928b4692e70d146908ce70c9219fc4a68973147e2a0c5a38393130e25dc8f686651bca02d40d68109095e07d482a4973929a318c1a283c51a4219fc32483cb0d62339c426884b012e32746d18bf12a6a12ec4b98a77169e47b4332814f0aa615ec3b195371fea1ebc5f680311696041c264908092e70f14690867f19ce0e4c631953517e2368c64e894d068a25dc8f68665094e15ec3e789ad1bbe33dc84d8c670c5e055c84084f712e51f3e71586c902ae169c4b943cb8f9e192441083cb0cfe34843588097088e339c5648b1d15a336545754ac99a421ac404b8ac9100e2b82564cd210d62025c220867f078a0d146db912915da299c1a28d25183a4b844c38a11141e4054261810519ee13245644447968e2c5c6db8ae487971f3c690867f0d62025c32483cb1042339c3a483c51e9e207c5688b4716862d346e3844716952b462bc8b5b16f22e246e38b870ece2e2a2bccd251422283c50a8a171d9e246c67b894d1ca622448f6866520424b6c36486cb0af22b4485f8b2295a311241a28393130e30ec93d910d20151f3e69086b1012e19244108ce716362d143e78f4f103e4e24afe47cf96d20d147358ae8888f1d9c5a743cb95a2192469086b1012e19fc40f87cf1e9e208467383cb16462c9c58c925b16390f2e7a7882107962adc53d8a3716be2d0c2238b5897b7318c5ed8e691b390f2e1e59097099252544c28c631a3e26ac8678d5d1bda2e7a867cded1701425e5bd8b9724b62e4a1e5c7430ece425c9b583caa12f293c5a78a9316fe2b3c22347cf9042207c56886491a421ac404b867f19ce425c3e78ae115d62b945118aa314ce111e1a28d25088e4052734c76d1cd2150a5edc9b918c62f6a3e7c7cf163a36545a3509796462bc46db8b7c9dfb3bf44295081929a25dc8f684a702ae23444a9917110f91f3e3e78dbb162d373e58f8b491b2a2bb2568c81f1a4219245a2885f16e619fc5b7882116ae2da46738dce90bf19fc7a7882115d22da46738dba8c93348435880970cfe04941db84151e62219c2d09449103e1acc21d819b093e0c4c19d83cb0c922c7c5c687b110ba284c7488e7316b620847a78b791b6e2bb2324c1252102348433f86b1012e219c40f8f310b421054a24843b076e1acc0cd849f067651042f78ecf19ee48ac6d68b27222e4f4458e885f0c9228545688b18a10304942f78d210cfe1ac404b8867103e3cc42d08415289210ec1db86b30336127c19d83cb21022bd457087b1068a217c5088af311c6311c3698aeea1030494690867f0d62025c433881f1e62168420a944908760edc359819b093e0cec1e58f4f1042510404b8cf72102425c85fcb19281e2c7284bc5ef2ccd420643386d32a8e311c7f490db16c10f2e5c48b23173e21745088a151d9e394c9158ded07962bc2835c6a70085410e1f09587032a01d2071c0e3011540bea1183e0a053010c5b78b8900da19fc67494a6a0330d149da4c05a6aa30140454c4b8802312a513ca271745309e67b8ecf19ce43ecafe40d196da309c5b740c9a6be4d2200fc5ef0052182c9ba80d10192007a7fac2b307c93fbe3428fd1a3c23cf27d3c6d921013e6627190969b3336645d74bb789d22edc0454d238df61be411684e500e932462af893e97f30b7c118493588b60f7a39bc7c90f9624fa183d3dd060e1c6622d893e826b04d415c8c91179d0ae640f8ba6826b10941d48135057210941d48377026a0234a2a8cee857334741ba80e105be01d42d08cee826b208c40f8bf90e720144396884b10d2109404683a90e360ddc38c837505720314b5d821d026a19ec33b8595086624d47c485bf1f4e01d4531873697f3212c434881f084a02341d4882306ee160c1ba80c52d760b7c10e81350cf619dc2ca89351f1216fc7d380750ada1cde49f815d0e6d04d657b8b83026a2e3c5fc8e5c8a3317d4691408d811e167c2d0918d0b2a0ea4046840f0a3208741bc93b3103e56fc4118f249e931ccc19d82908a330234207808f0b3e16842ca808b09723d2428c80eb103e56fc792408d87520ddc1ba80e5043a3e64045c08b01193e6640f808f0b3e0ea491b85952062168430f837701ca0dd410e84b90a32196a047c3a91f7a5114a8e408d811e023449f4f2595ee2e3c59f8b830bea3c946304f4987520ddcac890350b3e189a648c071246232427a3c7bf0f0e203c2c787629e4f03b43134f1181220ad4a11845b09350c7e3a4865300a20c7c14b4ea196ea1a2c5c74e8f8f8e1f1449f4e8399ce099c1a28f9d142233dc47194d70da6207c4194e6f96722d346c28af09ca32bac5828b5916d2497c5bd4e4f9aca2eba714c2cf067d385600d80730b3e4f826f3c3ad04cd37161a68b3299f33be417c92ec988721746218a34995b50149144ca38416000c93a8365031240a2255d4050955319e01a80371f35)) (q (ReplayFast.packedGroup 6 0x4ec1498c93201e0ddc00d804f1062148c2a642939042339c40f814507c2260c49f845b103e536c7758a112aae238a0f1c81f068a2c8a0a2d4db2142238c4728a1112123f047e98f9c82770f2c7a78103214223944848fc082070ec41bb40f19042339c40f94db033e066c0ca90350cfe12ec0818d3d0a76178429f8019003620ec649813b01e20f2c23e8e8321e104ee24d830707ca4284b708b7081e3536c1de814501ee045c0e0930d2142239448495d48017219442888530342207c078800b0b3a01d4638941f05a60b7416c90a11ada20544068f910f5e04ec3f986170c3a419417f883b27a61da41c8853f0faa218c149809114220ef40f18ddf0ab24b3a09dc59d00861aca078c81f10ca214442981a1156201cc2bb8c15274e1aa4356859910160c0c2449225012e269c1d8883b01e235c40f3809302761f542a1ccff06f103c691280971ada1ebc43288510d5a20843548ce7103e19fc2f388631422283c7678cf7129a03c45258b6f16fa2e4c59c8b8911b218c40828ed90cca1eac62d40f1812e219442886a9244a35b43d7886314221ab467385e701e2371485b8b7a81e333dc76783b1012e489442886ad0d52339c60a8853034219fc3188d5d0c5e03dc2788fff01e203146ce8b5710be2d12078c30306f233fc10e82850faa022c0a180f08913219440587af1042339c1f4867f0bce39fc79884890676123441d90a11042207c80e8b2316de2df45c98acb151e2c2c59c83951a6e113c2a1920aa03b40745908b09166e0e54122844f20ad407685088210da62394470897718de242448b8a0f10c65b74b70860f145a009c26180c5203a2c745828abf16660e548628bf12249407641088d90c6213c407b8f7f1fa640727bfcf7f0cb139fe0d089a7079610ba558c86510a2214c0d083e900ea48c4638941f05b22ac2146d0a112360a3470242ff85fe097c3ea801b1cfd2ac6432880d0f5e42846b68821103e179c9e991070d66193c41d8625072203144318a111236377c87182ed06ce2b8458b8ab11639438e8508e0517fa438a883c81f10ca1fcc02145e78f2a1cec43285e6a1e32b8458b8b15220e2c7217fc30d05fe203284dd23d21361bea877c41b143e0f9405f819113c513f639e84fca1c3203c247880aa087168481a9042a0fb0d8c3084ff78db625dc0f98710870b0e145744fdb8f16455c7fb907c84db0e6421e8321135223d44a092cd1c5617442eb9109112e2efc024824104d9143e28788549dfb10b477e4f4d90ce10948028fdb1edd372e080839d1b5a372c8274e799cf23d32073c0e7229d433e9828666a1631d048408c5f085a403a856c1c50d89405e61a901697f7109466f87fb17f60dda831c85120c6214a84dd07305ae0cf283ed07d10ad26764ce878b25ea311c00581a123dd425e070808aa1031e8493945338a6652e282ad6bb06ed412e2e386c4a01f0ecca23500b8f06412a180c499093e0c0419f4fdb875a52427a6c78b188e21440d0807505ba26d48564e93a53a38c46a74e798f22214460a8e6b8b3a2022734ce3110b1373e37c86fb19fe28346ddd0650b821d926b7c7c10f8624fa666c89f21de492262fc741050d27362a988088fd71b4c36b824e8ebb2bd45c08101188511ee3458e4085870e5449141bd90f213045f040898f061e1c7b887850eda1f0c3ae87c10f7e1fb43f7875b127e06f40db808905861fac23d8b2b17462e6c0db843b093e0e444918b13076e2eba491c3451a4e248c5fe47eb87ca117424f83ad175d0b0e3df87851ee21e0c3ad87c30f8224fc3c38089037a1d743f5847b036e1fbc3f687af0eda10ec22d849f199a428416191e70eda27349d78b20939b0e443b689cd076e57924e6c7af0eda27343b693af15f5273636989cd2c4a0fdc62f49cd9fb62732161c391166e2c5459f83b70772403c57e8ae31a4e09141614ccd8f5e1db421d92c9036e06f433f81a32a2603b42ae47eb836e06f43f787ed0f5e10ec23d845b093e479c3f583ad17411fae59c876d2aa111ee1f2845c81131fbc3f687eb0f5e1db481a951307d210ec6668d6f1b760224a11847b1076373c41086530c9e0c7cad14089887602246e7c55d1c8d36ee20c842308b935be5c88b9b1746218c3698a0f1ade25dc1a68345168210645954d6f8bea42c2666c3e908762ebc8f38842811310ec0448e931c8d30ee3b285c10ed130763b2876b0b2a15ba568c59d0c492b2607481a10c45267ea0f88650d5a4bda447c653076603ac0a44807979e38bc2c88f4d233d079632a804d0e9a53fc79f801903ca024c291888e8f9f0d1459346b18da6130c26580271bb617bc66887b119b2238cb26885903e6283c4a691ed0cca02dc2d68fe2842b526c3b982148c932d8c5b38b5d1c062d7a1e5c8210795111e5cf8b5f133e2e4a1eccb631db22e5a1e5cd210d620f2c4328649012e19fc67383d9100e111c5a28b691b762ba2223cdcf088e2b445a34447878a111c5088ecf1ac22bd43e78ae4888f21742248446900f2c6c5708b17100e2c721eccd2119ce1ac41e588650c92025c33f83d9164e2c5c58e8d251422285467b8e530c6237b436580f71cf22c624a7cac9129e2d625f6c3e507be06f423049739ade4c9a4a7cccd219d0f661dd8d2119ce1ac41e5884b10ca192404b867f07b22d145b58b7316e234944c38a0f142a) (ReplayFast.packedGroup 6 0x8f4afe429390ca179c005872f0e8e119c1a28145027603c429f874908fa0a4c80282fe81e3113c078447d868a11f4581902d16dd11f61a286e1047b0d144b189932c8e14a4516839517fa4b541c3838914962d7c9508fd90c5e090411e810509e50a4e2f3800b0e921cbc3a3910708ce0d140a2813b0cfe156429f886505260bfc831859908fa113c246839516022c148608b0a891b270c1f4834500161d1c3a480530e5e4b541c486031a6e03dc0628ad50772050c24681dd1ade54e22acc76d0f0a0bfe17f847c8277002c39787490bce33a4798867f0eda1e143fd89bb07220ee409d453f88ce051400587470e5e1d24492892b1372318c484853f19d23cc4afe867f0eda14a43058d2709922d7a29fc467001624944dc8cfb125624244948967197a318c3978345028a1d1c3a485e710ca14ec80289c32bfa19fc1f4964724fa14a45f88a2d2a6a3f9c3058971072a129c892453ba9b625da294cb01160a35745854523872a2c32233c1450bce2c8467185e700161cbc5c9874916120e541228467070e10ec2278729166d119e2f3800b0e5e2e4c8838b870e8e2d74495890921b6437a0a2c82102890a364948c0f11f624944dc86d3048a35fc10894a50a523152132cb5d16322c045a18b5f068a08441ca824508924a0449189250eda32f46d28852828b441c00587470e5e1d242f3814509da42841328b5d16b22d6c5af94c30bea1b4c9114265828a13b4883800b0e5e1d242f38265166e2dec5c38b930ff228044954265828a13b4005872f0e9209945998b1d168e2c143fa8b7c84cb051427690a100161cbc88387490bce21941328b2316722e245a68e051f1e17d41f589171262252c47083cf29b60a6c9c987850ed219fca2f42658bce002c3a49107028a13b413284fb0da635fc5838afb04cf17d46554265938a32f413385f5163e099459a4267939624246ae414580161cbc88387470e92179c673814516d22db45ab8b0316de57f412284fb2292265a0a2c86504ce4bdc33f800b0e8e0f148838ce7028a046439787490bce1f5c41e828d14f628dc5ae8b1916b22c0455b8b4316be0d141ca824508ce132c291891d123e300c47d8c6f1a4e3b74a9a908e8a47132c1088a611ff20da45ed80cd11ee3332146c86504ce4bdc33f800b0e8e1cbc3a485e7051a291c5458ac71642338c5848b7b16962e4caa3839509f6264c4cb899b148a318c65e8967181e24b406a91c114c25b04622428d90ca099c97b867f00161d1c1e2910719ce1cbc3a4883d099252544c2898b131e347c6018967124228b4b23828d1aba42fc2338b04851b002c67d84c9220e1cbc3a4886516462d345858345216a2984208876d148215dc83142678bce002c3a4872f220e339c1468a111f39051600587490e5e1d1c2f38865028a13b4ad1414599ce08240a28267078a4bdc33f852316ae2ba45818b6f14522c6a291c57912f9099e13389991685099e13390a1028a148c5708ae915c62b7c5728af129ee3762291d0a104ce36b44c98cbd1c0a1b4c6f18e0722022bf2276c865133e352a26dcd6d16662bac58e95c7168d12264c98e5c88ff17d45c54269a09a227a104cb8716b62c1c58f8aed12f62daa0a2ce511639040e5a484431669034658a84db162d002e0058cdf10ca034442a8dd7085250b497b87850eda179c40f81030c4e12ec77594bd1421040e850881f29b620840218ce70911030e061808a81e32c545998b37167232ac59740d181e2002c66f819f0f3a3bbc5f48785206a2084068833b0796339c2f3881f0206536c29140d18bce002c3c2879d17d220847778ce701e220043f78cdf033e066c0ca90350cfe1e6c3b68865103e03441bb930b075a20c419e8095264e09a2068d4db19ce19fc23f80d1107613b41c8814512ee237c47292e52af223dc4928993180631bc63391cb0dd242acb6b95fc81a32dfca6d8ce7164a25dc4c980d116da551c1b8820881a3237c601853b2a4e034229dc8e518de237c6018d612dc2132429d8d27264914ee56f8655160113b6a6d86bf19ce4c34922898307ca116c15b893f003615d42e484f11b922dfa23fd0a119c60f14922898307c20f9423f845b056e20ec00b81171efe19545278acf164a2dfc579856716e111f658d96dd16de2db41618b0285ff536cabc8ee12dc104eea6d8b9511be300c374813b2a4d0a4e59c8b2f1aa22cc209dcb25161a08446348af281e3002c66f819f0f3a3bbc5f485e7206a19fc3cd876d103e208467380f10276324c8078377020609a400d804f106213b491a413b90ca03c440987af00161e747778be91042339c2f38785103e337c0cf819b032a40d43cd813b05fe0a4c0a280950b8a0f841f28d43056e127c00d883109da151a17fc82119ce207ca6d847d0faa0c3c4c1849b0a4504ee67385e729b621941e5813b2142238c4728a111212218c227927c81e3002c3ce8eef17d2208467385e70f0a207ca6d8cdf033e066c0ca90350cfe1e6c3b6886501e20bfc2f2826908fa0f2c850950911c6126cab6447d9042339c40f94db08fa127c29d447d903e208467394db08fa0ee429dcd43261a148e85084899fe23baa23ec391104220e21ded02915e109a604b900f06ee040c1348de7119620cc6a8899885ff002c3ce8eef17d2208467385e70f0a207ca6d8cdf033e065481a88650bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x30b459e83b30caa3d3c427892509a65ada3f9c7ef083a2f9c77788508fdf21543578f6e8f532d441c98345103e2e7c92b8b970da619549fa9339171a3fb48bd879b018a137c1f4941f06ce43a459e479d9946361a3cdc65308ce1a947f680e92b991d4e10886be82e326146318ecf18ba32a44d58ebb1df20be40b84607868a0844303472f96e62e345d6868515a62a5c5298c63000a43ea35fd44108023df223ec82108fa2e0233cd4050c3e188ca4e84df0f99185e075925c81ff20845bf870500861ebc10d86030c2e0bb407f461790422dfc38280430f5e086c301861715e5180e3a483b7239e21ac19d864f063e025466240ff903e2d842338b951752086c3a494db1a421ee43dd84fb159e293c3018b2501fe2bcc3298d8b169e532c1a283932ae257049fe46038f5e086c69085eb0c062bca30bce9f169d180e3a48e9f169e023c435833b1e8917ae1d8865301d64caca7885eb06f103fe27d924d1eca48143018a111d8633dc977863501fe282a301ca4f159e2a4c42e860317aa46ca301cec319ee4bbc31a81b11415086e40f8d2108ce1e8c10d874d0182119ca8f85790b92224c97f867f10822814748951f2aca58a22e4d51f29b655943248e99184a2e7a10dc467103e086c1d88d590776325c1db951f10423ba44498101156a03d210dcd21103e119c2e485791ab22084a8f86030c9e20ec438821b0cfe22ba10dc61f0c46137ca4e84d50f9a02fc8be808b066a013410d82988c07119c449951f1752592432488af1422283c50a867f1bbe33dc6418e532a62101c30186530c3e12eca5e4603868a325c1cb81012252319c8fe8fbb2042537c27b91508b93119c40f8d210b924734301883b0ca6193c30b46038b92119c690860310e1185e02887a30176089ca028617231a189c661808b00ea15846408fa10bd247acb1086788c2f186c1bb4603a39a20a41bb808f01ca1a8c647808a8bcf2b046258c3c8b930fa440f84670af2547cb1b88428af3119c5d44575889e30f22acd1350ddd14fe74787248a7751d459245299aee37ea276c3b11769119e69084671c4a13b4414917a86e7067416e8373085d13b6352846726763fb4740865309da2cec5bf8ecd15e513b62338e2510ce2d3a233c6a519d22d3c41087a90d4a13b4329861f1fda03a42338b9501be12ec0058ba516fe207ca6d9649173a28446868ec30dce2d843b6901b284113b63528ce90f52002c27696cd0c9e3734367951b135113b635296a888fb04044c3446789ca3234a1044419cbe1b3a1d1c39318910e16340900286170c2c12e4355843254ac8018b2e86a71ec465f40a38e0a2c5c57d91170892028a17fc39f219509961cf8bc9080216e4501423d8e86521a07ac0f516a908269cc8ba2828b057c1f34103888253dc58b40f195e22e248338b228083086457e400b841203c400587490bce1d1c029847d008103c60788103220e002c3a387490bce2db45ab8b6b16061b4c0a28f16841303c4081910700161d1c3a485e7104232145b68b5716d62c0c5b486d3028b13ec5368d7e81e3040c005872f16de3214410810300161cbc5b780410e8e1d2402985e705fd0106078800b0e5e2194020810328562dba078c04110ca50ac02080970206002c3a387490bce2db45ab8b0315d22cc4369834d1bc63c5a020c103047a002c3a3872f0e92051402084ed16ae2c0c5b78ae91636549c52886d3074601141a28c16808308f4005872f00822c8c41080f0808342840a28103047a002c3a387490da601045ab8b0315d22c6ca938a5107460822020c00b0e8e20840a286d3214208f43a4804116022c149308ade8083002c3a38821028a1b4c850823d048a01045ac8b1915ce04041ca92230715010641081450da642840208ae11bc62c72020c00b0e5e1d1c41081450da6428411e874904220e541328ae3008232147034265848a08260228c16828b002c3a3872f0e92179c5908b0916ba2e4c577882114522dea081c35500161cbc081823d0e8e21941c2820910420ee40a28f3110a2428433f80f116465c1458c4209870a0d54081823d00161d1c39787490bce0d4c10490a1068a33a47988b190cfe4b12104c5e700161d243978747047a0d541a983850da6180488382090d0209921c2c35508cd09960058747047a0d5488388e52dc231bc132846686ab002c08188650a510d4e5c9853b16bd099630084c9070a2d6c9158b18828b1e6c3fd8c711972127a081c00b0e8e441c0818b5b0e5e179c3a4823d10ca1a040a28e4304c905165a18b5f16ba1b4c5808a37165e25244108a11142a2d6467b8ddb11c6394c121835506a634b2081c23d220e002c3978145012e14fc5c4810310425bbc5bc453f828a14fc04b800b0e8e1cbc4108559169a2d1c596834d0da654f22acc6010d023b644c28c5d1a3e252493e453f812e002c39787490bce2e4c3a98b368a772c8c585925f15e114a61d6842517f6214a11ec23d220e208467344f3971217bc5b7448d970e17bc5b6423d80161d1c3a480530bce321411e847d90420bfe538814485270e54726423d90ca002c3a3872f0bce1d242768c85220e04ec4108b4716f62d645828b7d16663b9c146942b163904ee40d88170bea2d6c5838aed1bc62e22078c145190a05141a2800b0e5e04ec29f87470e92179c43280f1052619fc802853b1326) (ReplayFast.packedGroup 6 0x5c5b980ef16c62e7c13c8867003109e60da801716e6207c0218b8d0bde2e7c13c883b07220eec1d983b9161e1fec5a84279903e005c0218b8d036a2dcc2f780ef16c62e7c4108b8121b62e944c98cf718c62534508958d200a19fc6d183d90cca12ec3a1899d139909a640c84fb0bde264c4e291110c6506d640f801700862e345b98bad01de2d8c5cf8119219a1a2c5698a9714a613ec46c8a45000a264a00cd3f52d66433200bc81f173e006400e81b5171a4fd400b95b9172e1b4c6fe8ec32881005e329881f173e005c593801d16a24fd41348871107220ec12283bb161d09a632981b5171a08dc00c80ef103e119c3528806836b00745a880ef16c6207c5cf938921b6433200ec269175a006400b8b27103e2e7c0778b6310422e0400e84e5036a2e342fa868521b645544c98cf704f22cf20dac0190ca606d400e84dd09ca005c11b8075051a48245d2428d848e3ddc16e822905a2022c9a8952a846f03a43538622836b20845c08269003212ec0778b63103e2e7c0da8b8d018256e43b68b970f4608dc3d78df8836b20845c08017164e09a45d68019068a207c5cf80ef16c617d40da86d3172e1d0c272868521b654ac4c98cf704f3508c4a68a1120f506d65b18b9f10422e0427d8c7f12ee1ebcab289c502e635fc3a18b0e803300645d681b504d3219c80f8ba4836b005c59381b5161e0e541a2881f100100663298019018a189200cc1b5002e2c9c07780530e12194c134862904f219fc1dc801884d303a440f8017104206d413480ef16c62e7c5878245164e2e0427d8ba524121c041028a0d18661d9440b87af007509e69278dd284d3005c593881f173e2c3c12280ef16c62e5c00e8b51051a4fd496f41b5802e2c9c32980ef16c6207c5cf861f153a189433f80c504d22e5c4108279036a2eb213ccb8109f645ec5c685f521a109a63a18a7f28ae1be20dac017164e007400cca6916a1005e32980eb0c4a03bc08b801701d60ecc32993b3246e13b4113808b09b22b2403a40178ca6005c00c870927624cac115859d176d045e07583b300a6492c08b882114e2139491b90d506f1045e44783b30ca638b40da870928f6045a0f4d059142100761348bad103e2e7c5cb86d301de2d8c329882117023a6475784fb0b921ebc3dd81730e12187c312801d01d64344593401d8cfe2b4c54b8a530bea17dc2fc8b8d280a57dc00e81e90aaa21f43b688ab1082322477c4173a33e05ca134c3b9103e2e7c5cb86d301de2d8c32988671042407c6fb8b812aca50dc5c687cf106908de0608a8d25a508d63428e2282e72a34969876281df08dc0778b8d103e010c5eb83b924ae2e5c1348b27173e1b4c30086550a4a04645698a9714a60d140b98c83197a25dc2108b0f07ae1d34410886717022eb47b285f70bf2481423d8235269e227a11ac04d164e046454b8a53117621f406c81e906d608d405d9515208209e44f8447b840a082c697887d066a56f444f4421868a1b4c1ca908482e708dc0778b8d103e010c1348173164d09a61dc8cad01d610841bb4173941e08dc1dc881f01de2e340219257172e14945cf811915a62a5c1ab8173161e01343a6821b10ba21640b5843b0f5e363460c825f046905ce50789c511ee1cbc1218ceb1df246f2077c23707721194292881f173e046454b80ef068a05cc1eb846b10420e545cb8b810da608442fa881d12ee181c490940906dd05ce11b8119103e2e7c07783450cbe119454b8a5310ce2eb43428269172e1d0492b882116e611ec5c094fb0cde041c80a89ab1a321b2c0b8817321f509a611b8867175a1a140778119103e2e7c1a2846515a62a5c52986d30f522c3c1ca82111c96101c204836f1372320c65e8977074a4a0c651826886df09141b747a9903e2e7c36986df046e219c5d68685077203bc1a283570e9a20845c085f5267225dc4718c5b0876283c4d095bb13e2123c83d472f848a0e548e445b19e9a50da077c23710422e042fa8b270cbe119440f8b9f02322a5c07787412162495c5d68b730dfa11ec3378171020e26ac5078d1921f61b2c0b9c2f928f903be11b83b90caa207c5cf8b2701de2e5c3698ba51e9a2eb439795bb081e4fac32f85b12c8a5c5c0b9472f869a113c62d93390bde2e04a4c8b7282e7103c1f2893502e516c68ff8379167a03ac62d85ef16e511ee5c08b7312261cbc4c94237846e3d3c3d4883d10e10c563698245073221145018a091d86376c44889f91bde335423984710b62075418a4237961e207c5cf824516a220cc3d493f5046e1d0441c8b270eb2495c2708b7300861be45c6876d08f520e690692de846f4fd43d4883d161e207c5cf824516a20e644198ad314a62e5c6ea87bb0ea62c9c1d98839046e2e341a7889310be4d6443283e906ee0dd480780dd2c8a3044465c09117d92196345815a90bf289491b48398f5220f432a838d90e220ea1a7c6d310ba4ce4508834f06a2377c6ed838d2bd633523a9c399068a1d4a419cb51167a207c4278de1129108de11b804290032e7c9fa958d1bc22ff23d4d0cd0f522eb23fdc245164e0d14940892512ee1b4c5d28e79172d1ea640f87f5164e1ea431594fb16a22e7c5698a9714a634649fa958d068a0e4c76847f58c562d4432a881f173e42c461687f5172e2cf43698949141e0df4b5b47f5903e2e7c8588b970da6)) (q (ReplayFast.packedGroup 6 0x169c2ed897911a5269e4108b32934b2cc440f8043166a1a2c2f7899f14063b3c30584c9165e20847e99548933f119434585ef06ae28bc557884510821de4a05818902fe3f524ccd01f1675076648881d89317318c002802892fb205c40d83a492cf002c59e48f391e6093a0ded10b0dd21b9c10581bc925748246914923a3be572248fd12101bd236e293860a842b018410a488f9fa63f0a2d8c00b0b61219630090fa90bf380c9c64835903248ea403cc9d15b90576315815c90031f0c7c9423d803608f23fdc34d231d1f3e3df8fac81cb4f64233408b81ca022a0b1c163011505a60b4808a81b7036c04540df81be022a06ec0dd011505be0b7808a817f02fc04540ab8156022a3d4cb070d162c0a3aec6811c5516f67188d9087b32dbc6da8b6881c31db43c1878b241205e400680e101de1d7441083d90aba1b7c4d285bc87b3157436f84650b7a21044fe8c5d0f9e1ea409283d88f9f26cc5c047a9940e394c5018cf71d9e15746738da30c5e18c43d4913b1856161c77281a9099e076446d89568b7b157452d8a9f16562ddc5c285bd144d1ea62ae8ce702321f3c42089fd18ba1ea45b98e3716dd1f3e7b68bef144d1ea6501913b1d9e46bc676475d90421e0c3c5800d01de0d5431c876d0de63cf45018cf701de0d5400687830eda1fec5cf8b6321b62e02379cb8d17122d6c7df8b7886ab1d0c92a418f802e2bd2077c80124ae1db43c1800d01c21e2c077875d16562e8c58994a30f9d03be379878b001a03843c7878d0f0610ec40380ef031e0d54a1187a910be20d4415849490bf15743b681c9227621045d68ba320062d9a41ac78f0f1a1e0ca118f2b093641d419f929305fa55643b5418f81de201c21d86f301c200343c792090f1a1e2c3c1835528461ea4ac0818f07c103c60788b6e8f533ecc19f43558aba0d54b7240ef900e10ec37980e1001a1e2c3c1876d0e8203bc41087a92a0920ce345806c81df48243c694231e560f8483a816301dd201e92b88018f060384006878b0eda20045d68ba3294630945b348018ff6005c41095248ff720045af87fb16b52006400868517123efc8a948019af62102379c78b0eda1e0c00680e10de656d49fa936b1aa61fee3d882348de731cc37990d9169a2c5c57f87cf868a0e5462746f388221bcc0518b228de7100461e431185620c42183cd5d16b50576b0586311aba0404573412b986a2b941ce8afe81f7089410140e181c21e3407d87590f164c5c09588211dd200343c792090eda05741f083df032a1f340b1875f218e556c045855d19ce1bdc42089b10972280c2788cf70c5d057607d80e10f1a1d643c5931702562084774800d24121db421d8d43060e0ac43af84610382057404586f32ab603b43ae46f38f163ba4006876d0dee1bcc25c852124aa1d72183c0e108761e3407d87590f164c5c4108ee9001a48243b683e5032a431c3ae412b85660894795952317d9038607d878d0eb24c5c3c5800d0f1e48243c1876d24ca0eb4791812b06ee1bdc06280e10f9a022c1f283e10aba1d7c1838821097214246138a0314222104513411d848a377c47c839d04e604741c54639975a2e145d18b91002a2d9a276d4a716dd03ee3c592090f061db435080fb206a067cacb83770dee0eb44188d6d153a13b207dc00d0f1e48243c6878b0f061db407d95ff26261bdc79386a11042339c31c8ef50f522d045c28b131b962be23d4c55d19ce1d740b593632db91d7642e855d196118e66b684ed89da08222d0c821002e0f5a276c82102d630f45088a0f07d233dc641900f2a924d6ca6b40fb8d4220841c883b3075a20bc07d42099746271c6f0820887af1d745c640fb8f161e0c6b6876d1dd238e442e8a11141e377c64192d51cde3efc52a94c324aa5a9a006d20901f60f5c276804320d6330c07686f7001a188a276c81f07ad11ee21d849887af11ec07d83d724121e343b68b3f18c2283c6418a5516ea330c07686f72aaa168207dc0fb0f160f5c3b684ec81f7207c07d4575903e3ec207dc78b0f060f5c3b680fb175a2cf459393af13fa31740b540fb81f615d2319ccf52b5915d63c583d700862dd45d78b3f17422ca43d886952b5d03ee3c5878307ae1e3c3b694050c66208407d8b3917463b242ba40fba04e03ec31c864c81f71ec45c28b6701f648fa384c44f28e919365978fbf166518e63d890271796283c5098c831d224ebc6c88b188c672ebc59f8ba116521ec46a293ae8b9b03dc4b24317a38a0c5c7a1416582ca022a276c4ed175d16868c18b5289db2ca42768b3e87b32cc458d96dd07b113b622783d987ee30f21ebc3d907ae34821ecc78d0eda11ec1eb8b7514aa27f462e885d087659a4a6c43d787ae48240b3878f07b111ee3c58bae87b3501433d92430ebe0f9c1f294b7038a326431c86c487af48240b383d71fea068433b43d7a412059c63c878f0f1630141eb808b206a067c69a43d7980a15ac33e819502de01d42ad808a85b7260c7fa95b2851b067c77786a501ca0b444f14279884a33bc429819f23720b7c5e785a1248e1aca0dac5a10932125c0cd82db00e903be26b808a80332eac00bc01701de2d8c00c864d103e010c5cf8b7317022e3434084fb132a264c6318da3098a12f467b89ad132e303c5228a9714a61b242e6894d0bde47b43328ff7015e3f8a00cc1b5103e) (ReplayFast.packedGroup 6 0x86403f499f843a3d224bece8f101d259e5ca877b141509a65d3899f175225f44b383912a3e3f4c40f882116c2536c08b8b7100862e2c345881f0086339c4d3834d00fe103c672967716f62e4c6318268934f339cb7088e509922424aa3499f961a0e545924999a4a22e524becb0d07322d3a4b3cb0d073a2bca460c7310bc2202a452c6c90d9616146ba454d8b3a13a2296c72d000d13be03f8b3e871b082c37542e58f72315a11ec733067607f68b0880e83f70a840fd41f983fa08ba03fc81f05ca2cc40218b350d0201fa05dcbfd103237ba03fc2e5166201fc57181f91672208459990391c6d01fe2a6807f017619540fc87d70a9a1d04277823d162a0ecc858838c847b02ec2a6874105ca010c1ab8b3b01de373a0fcc0bb05ca010c59a8b31145e2abc5398b3d00162d0434581f902323f4c7ce898b141d07e641082e51662002c5a08b39155e29cc59988c12a9102ee05d8b2d05ca2cc40218b350a9a1a0411e8b1521420e4c2968b3d00162d04ae181f91c95132e340925a847b02ec5968b2f05ca2cc40218b3516720e146928b3d14223b3c26540bb8a9a0b9403f80bb104219620fcc20520162cea05dc54d00fe02ec59e886b0e76473c41d8821075a55d205dc54d00fe2ce45978821166613ec1728b3100862cd42f7854d15c601446b988a513261d0c11e83b703f232f405d8b15040a4062452cb2f15c62bf459984fb048a35cc4cb87b11f7119363a08ce08a5b26c459c42e58a9a495c59c82e513622cf2172c64d162a153439d8b3905ca2bf4122882124ae2ccc597811709f62b8caca839d008a4d1c47a896104e6519c296464d8a9a1cec59c82e515fa0914326882116661e6c5718a2924ae2cba3cdc6531b1519365968d6d10710b964d382e507762b8c1db8e9f16590b962a68b3924ae2cbc1728821166619344358b2d1ada3a7cb778ae30bea1e6c59a464d90422ccc2a692570c562cf43268b3885cb153492b8b2f0e862ce441d88210d42194c5998ae300a213ec74f82e5165a08e43268c7516791fd634286c19b72436a249c7ef09264bd22a6c821166e15343fa88a5165e259c57e86c10fea153441088a5165e259c57e864f00162d043eb8b39166e29cc5018a111a4a3e749558391075a2c54aa18421240a0dba360cb39048a2ccc5178aaf1bbe33dc6ed824312fa3f4c59686c12832041c0828ab919a925f61228b33145e2abc5719595073a48741c549678e8e193c59991cf111e2cb474f8ae2914b20845998b39166e1b4c5178aaf09f63abcb4a8b390a9a002c5a08b3710422ccc3698e990f761ebc75784fb0fea28bc5578a73135a284475d85d31f3a3be43018bbf15fa2f846bf8d1113f11b0659c8245165a35b47ce83992171153659c95bb16821fd42a688671331153659c8b3d0f6221645088cf71bbe2cb42a68ae310423a74599454d967a2ce4add8b410f621534360488d8d0217bc71b8a111d9e1ac430547f580862cd43fa8b3716622b8c340888d08ca2ce42f786d3145e2abc53989671df233ac17c816b1156002c4528b41135a280c75d899f1e0a42841b849678d0217bc5088a0f142a22944a6802f1ca623448f68c1326a6055a446cb2d26863e723fac82116662ce459b8b3100862cd44468b2f12ce2cb42f786d31a4a360c58a897d1682002c2a6954f0fe925f659b8a2f155e217a4b3cb350bde2cdc4b38b2f111a269a4b3cb370da60ee47e98b3d2b761ec45a088670b623d3c8508de915f922363698dc71d2e1a2c3d88967168101fe59c807f00161cec7e98b411b162084597865316662cc48c9940e80ff2ce459e888d1662010c59a868107721ec48018859165e2844507846b1d9e320c4a6886700fe2d02446cb3d13662ce2277c54d09dd1ff63b687430df513be5a0879b166a0eec59c84ef138e284450786531d9e320c4a6807f166115363cd8b351672002c2778a1119ee15344108b3321b62cbc92b90b112f9153659c800b09de28446ed8b3d0f622cdc3fe8cd109e208e441083bb1672404402686550e9a1534732809506811e6e59c8043134a194c4dd8373162a2d04596888d0a6d0dce32982370776119c3cd86a522f63fb4b198bcf06e610bc06082d91e760a64026919e938f2d0443896712b7526ee32980e5239e2d0459e95bb1367495c4d8c8210c9926962f580428e172064385838a92fb2cc441083bb166639840f24979841625f490145db8d4a57ba2d3cc5d1df101fe51785ef0d02183c42281890c1621042c48aaf059a359c6a688cd0cca128c03f44cb8bde1a0430584bb09962cbc2648b37135e2cea265c00b16821f5c1ab85ef0d02182c3078a2f155e1494265899319ee320c4a689ad1d76211442086650d92161c166940b0b4e44da265c5ef00162d0429286850fae28bc557881f1672132c4c28c631d9e252c4d58a031d7619943648845108215fc2d382cd2225132e0058b410bde1a1430587470a4a1f5c265897913fa281c4a58e530cca1b242c384a30b4e133c7ab85da92f32cdc5a088498bde1a149b044cb80162d042f786850c1600a430085250fae28bc55789a51fce130c59684cb26f221246b388cd1a9a01fc4a689ab141e33ac89b407f8bde199c3328fd702ae01fc2ab44cb96621a2c2f787d7140627f45038ecf1296394c014860b0992132c3338665015e05f43ae86c902ae))) (q (q (ReplayFast.packedGroup 6 0x4c5c0b183e0841310b4095826d01de010c03f8707041235b43ac87650f5e1bf428e47a980864194ad5470780fe010c14d812b041235b43ac83f10e0e213c5b98b8d150224923accaff169a4364882470787e2299458587a90f621472216c26d0e822a84216881f01de010c37d86f909c2135c3ac8ab519fe02a404a9064885b207c1368aa10e8203bc02182798df61be450684e109ae2ad2136c8210e8209b46908a2d14f609e43838e8b08591c1e690874104da28b453d8279002e3bac5098a171d2222444638e45168a2c0c58d8449072a0c8438348c78e8209b469088c7145b3cec3c58a0d0df236ec3b448c78caa09e43a08eeb142228547678cf71ca62dc45bf87e59b4612ec36496e311b114a650a8e53142233dc7678da3193a4b746158bf10fca4052216cce7009e2164195cbef10b2284450a8cf71ca6331c36586c90c5e172c278854b0976182c65d427984f23484136874110ce3cc4394841519d21d9c41087a1191a10ec33f819b14f6218c1808a11142a0ee47678ddf1ca61b242e5832b16362da47078ae88657013ca4a84bb0aa214a45bf4279934e09b63a0809704da0cac233426d8e82420462f842d04da0dd4acb882b10a909b63a0908118be10b40bc820504f21d0404b8afd21621494410826c84f30eb4433827906ed09b653d807f025635b41eb8ce7124e28445098a15142e31744638ddf19ee3a4472988911a024324a6b8a2d04da1a043838321160d09b681086cb198e075c880826d15d92bf679d878b19fe1be483284e109ae02540548ab495c70ecc0218cad01d6344c91b4add8b32152256ac0eb13490fce1228395042210841f94ac1a12e552a55cc42113891f4e98887d2956b1d943b485c10add2ac673487e695432a8492b8b709543207c5d487412c92283c410866f16fd0c7618e88d888ff11fc5bf4a8d930a347c51a4a819906286a3ecc6c90d961f648d792989393063c5c68b8113923972119c0c5046529ee40f956494e7434c8b24a6d96921a145aa4a69a9462e8a530c7bf0ec9293e84b80c28b7f293c4c186770cf616fc49f4a4f82da302223ecb5108fa063a4d2c379045a32641bb413d81b2000c09e42db9c6e3774668411785b6284408b8f5285b7010c530958c822f010c5a68ddf19ee0b6c08b8a6d2c1e501457281011f7636b44d283b10e9a089c7048375165a0b6479a9356934b2bfc095824515010b6e67b8ec3169a010c25d82db0cfe18743528b55022e138c5a580f514c2283c641884507d20dec1028c54822f010c5a68b4314722b944d2811685b72d3402194e919ee29a46ef8ae5020228e45a184df0c9e135403a862301160b6c1108b2d149e1fec9ab8375262604ac11c82d901820a42534c0ed0d4e188c3298a6885b729ec98b8a7302ce0b6c1f04a7b8b3e164498d8b4e94e74c5c03a9239239a0a9c5728aff0256360408094ea94db189c30f80eb14d3193c5728fbb09f62d0a528d6570e2e2942530ceeb1f3a21746c6843b2cae29462b287870d4619ec12b816e949f0e441d987fb15c929065208a259dde10ac5124a4194823234076842d25e529065278a41193d293e3138a4189ca5972512ceef045a28941bd4a2f89ba1c02512ceef045a1abc646861d0e011ad634286b4869f0914121834e84cb380c1328b0a81472c5c5918411014528061f483f707be01fa4e6d4d30dd126ee3458c949247267473c4753872a0e74570401f8d16007a18ac9231c9103fe5d38a2514022bcc5ca80ff16c209a45a78aa108920c545928753161a2084176431584d22d3c2248ba7144a27345008af3172a2b3c54980ff16c22a8452789bb01d60ecc41082ed06ee2c3491483e90cfe0c52512c269169e27345d38b95159e293c5b8844910422dfc42f885c9403564c1348b4f1d3e2dfa4b3c68b131511e623c83131021185e1d786168c8b113442e430f907e182a07fcba701fe3fa215cd345108903fe4e682b929b613ec1878b8b0c8a28446ed8d7f161a03fc7c3464584d23baa187c9cd09f609a45a79389132909a64e6826916c22e9c1878a010c8a2dfc27d865300a22bcc4b38b25154228a47ae8b0d141708e463a4a01974e3fa45d3830f1542473c586826916c2259c59289cd0572536c27d8d7f14022712134c967164a20f45d3830f154227347e9864f10422bcc8e78b7f161a09a408082451f362494500c4211729259e1878ba715420eb44b38b611333193c9554967939a26ec4cc8cf714223be467582f91d76259a4f8c79b0e92045a4cccaa1174e0c3c4108b7f139a1db46ae89990bea2bcc5c5879b0ca603045d94999939a2e9c4108a3916fd0c3e1878b6113322e52187cba7061e0eb45b882b900862e2c2f7868b1542536c7e9882115e62dfc6cf925293332e9c5b882b900862e2c34589cd1b8e3fa2187cb2516e22e9c15c8043171617bc34594db15421db41878b0d13e21d1c4cc8b6093e32e9c15c804317162dc4550886b29b6293c3eb876d13e21ebc4058a93159e172c3458a1d135a26ac767922b131527c62f7868b10b235945088ecf11c60d6c014430f90d61d241db833b061e4c8440a81c90f5e172c49e47d5842210841b7430f86764c843ea830f0939278e3488f62939b0ae45ce49c788b605b41f049bb8ef22e52043ce8f010e1c924d9c6031a411f564068f910fa926c6b7687fa934f) (ReplayFast.packedGroup 6 0x1f5c23a893310010ad664183f7108a4ebc2c58f65087e1f5c23a8933068e0ad4523880198a21b8e2279048856b320c9d783f7108a162c7b28c59087e060409b8475240a0ad45218b491146221448388bd0dc608141088af5160d1b8e3008933197a0fdc1a389890e0e0daa15acc83275e03fc1fb88450cfe1db421f8181197a0d1c1e282570dc60dac06286271d02188c060864f09d2467c400950d00e201cc41993e3041a171c9be82b51c151b8e64193af07ee2114902858b1eca316423a8933068e009410586e31146221448388d3222a113c62d95c9017226ea565c3971cad10fe23a8933197a320c1fb93af108a162c21f95db240a063c5298c590d36228c442890711a63bfc22783972b9230dc8fc89bba2721ff603e8158887f207c64183f7108a19fc9d7876d030232f41a383c518b21ff492b81530e8620843798add0c4e139426e89bb04861bec7c58f89087d26ee0c08c8307ee211433f8c5924ae20843798347197a4ebc3b68add0c4e24cc77f814f29391ff664183f7108a1a6c62c847512662e4c5238b9727da44748db88cd11fe0fdc1e292c31dfe113c508913d2b92377c9ab824b049a0a7a383c397027906066908180873f0e5c06c4181990620f42ae8e48826f24cc6418347178e110c6ab876d2b92540414d839f03021b7c07f8acb14c204dc5b780430da62c345b54137888624cc6418bc703021b7c07f8d570cfe1db4ae4829b073e298465e844308ca0fdc1a3835710421d94ace89490f5e376c50b8891026e1c1c3114137878a193c329813709b639d487c4707818a414a0c0c39f0fae320c6ab8933088654040c08bc70b160d1c8248475197a0e4c6268c50873f320c6ab8933088654040c08bc70b1657241a3904908ea32f41fb839f004602bc451889f1ace23ac48388bb119a1c1c58a8bc90ffa26241d080d9137618140ac807d023e25da3fec1ed0ffa085a58acb731aaa063a3fec44306ae0f14130952b207a44e44a087b718ba353a383cc83178e355c2c58933088654040c08347209211d41fb8cbd2b920e7c011889f1176228c4758d67015e031433f86011d0203641d08c3703da2b6410b85050ede2a5c7f98b80873f0d9c1b5839f074200940f6818f11462f2438344758ffa2acc04f809d07ee110c66584748ffb2b2c55d8ad70136027465e87fd162a30dc1028af5154e0844563873b10421e6c55f8aa3020235e43fd4af5a39e1d241db833b0ca6193c5fa47fd8ffa03145698acb15762b5c65e8c8307ee4ebc422876d0ede19fc5638b2d186e08141238af4965b0e5c55186530c451ff65658abb15ae01ec03c807700b2015402b8cbd19060fdc1a3836706d6081458a8ad3072a2a9c40f8aa51c062b1c3fe93ae962b054c8e78653072e2a8a586c66312ed2bd662c8ac295bb03141b58205048d2b2e64192628a0b1b8c8f444a5894a43d2267c4a70cca23642bd87ab0b5a133c81d850492e71d340268133012a25ca560cd791f352a863a485eb00a23e32540d4050d4e4762532cc6d127d296e0b783e4945b174436443f587ea44524dac56d2062505a289c64b0a9215442898006918f190ca3d90ff0c4a2a74027808b00ea142c56e4865990e030a427cc8326ed090e12182469067083436286748f531cac00347598a061d462d686648e6b1eac332470791d6085a37ec78b188e1d9c8ab8851136a1d1469f45b18ea22142279c5650f221aa4b25448d80362ad21ebc2dd033a01d2121c21f045201d40b2957a841f1f0c3b282a5295d061e4108d210aba061c13682430e6a03d4449820f2c5a1c1c74f815b018a325c1f483b306ed090e690855d030e09b440f80f52b3e224cac68e9f1422285464b8ecf19ee394c32a87e484672bbc6d78b7a841f2084021801707ad061e1d6826d030e1cd402182332b3e1574107848d152e294c5698b0f172e063c5c68b9f2cf617bc369967d1b3e26ac4e28a0f26a6074c1218ceb11511236021846506ae13cc5638b8717262c245458a47091a1ec46b2885907d228445078a132a963b3c6ed8c83129a3a44062823f23ae199c332905f0c2627a4251902a89e7010c701876f09e62e245258acb151e21047e889fd1296199c3b7884113fa31745018ecf10b2217417c87b5035e2efc4b785b10af6130c2ab45b1a67a184c057910a841f296c5898b9b175a2e445d18a69144e17bc3698a11141e284c7618ecf1bb6238c358894d1d22429466b823f0c26199c3329061041e12a42d680b1256508ce21288671e9a3bf42874187875a09b42d888210dfa207c021959f1126339c1198c97031e195441d8707018a552c207849102d6061c0a347079126226c3838e368467224c6d6899319ee318c508886502d6363411947078aba339c5078c8314223b3c3078b7716d6506c5b646fd84da16c4690826d2a3e29ec2ae8e23175116c61d688670b6109b613680ef154110b60c78b73171a20cc5c040ef9a4208242168741075a4c5440f80ef0df61be411684e109ae51145608074885b207c3a0827981de09e2195cc892691082610487411a420cac13c881f01c10cae136842d009e0caa28ecaf516a236145c04209904208221ebd3f507ad0826104842d1dd6284467b8b7115e636bc5bf432b94f61d042ae882119ce0cac7754209903e03bc3a086fb0df208b411287a909c201d426b8d430412)) (q (ReplayFast.packedGroup 6 0x2cfc69d8347013617bc0f581590676238458889b71b7907ae63888690b3240120acc0550016105459f87d718e234ec04d8869203e2dd42f7878518722ca41a3857707d22e8426486d314ae2a6ca9c87af12e2238440e89c5136e24dc172870d0e1e1bac27a81eb042640ac4d1916d07a1027e63888690f0a002c2f193d51732027c588874b25d5027e108809f001621a480f8b750fae34ec04d85ef082a2cfc1a383e911c2245c1ca836481431d2c990409f90d2002c6a486d317422e9c398878526420e7a04ecbf1020a2a3204dcb8d00162e3a03dc55d10ba284450a8cf71ca62364663407980fe2f2c5088a0f1bbe04dc319407792ea155a02cc9f3180e1d9202bc55d170a2ddc6b4831c80971a747f2402180aa00848c8804a8067015401080331151015656b82f1013a2b0c021809f24022afc03b807900ae01ec02a8059154a026c55390211352317442c87af0f622b4c3018474813b027c9008abf013a0284220409fa4022afc56b82f11546027c0218ac31576114c56d868b00ee01e402b807b00aa0164552809b154e027405092cd0d8226b455b8ecf19ee1d3432a804d244e0fb446c409f95ae194c04d8aa708a6027c56991cf15660564555845315b6100404e83930892120c279ce550571120e2298adb08020e4c7b98cc126fd11d674f8ab288a72b5c0058ad3013f01dc03c805700f6015402c82f1013e2a92220c5f50881114619d83b52789019e20a80672086214a1c2c745224d09c60b1807481372b5c03b807900ae01ec02a805905e22a94138804315862aec2288ab701362b6c005838515a509c62288ab701362b6c0058ad300ee01e402b807b00aa01641788aa508a62b0c07284670d4a1ec41388ab31d262b1c557917509e6507a229c451156e01dc03c805700f6015402c82f1154a208455f85dd2c8d114604d8adb001609841388ac7087f495c136427180ee01e402b807b00aa01641788aa501362b6c0058ad30f62471c9c889de813f1ec47d2409b85e2026c4108abf04e22b4c03b807900ae01ec02a8059154a027c56180431c06495c563409f813e0274050868513ee1b343b6876f13562b1c3a0864d0cde2aea138c821157e026c569807700f2015c03d805500b20bc45528fbf156d026e21f8ab305e209c4555845101362084b23409b84e22aac4b588fd00ee01e402b807b00aa01641788aa5013e026c1ca965088a301dc03c805700f6015402c82f1154a026c04e8fd310422a8c1ca8abf02020914560427180ee01e402b807b00aa01641788aa5087e2acc2298ab7048a114403b807900ae01ec02a805905e22a9404f809b104246a44b58acf11fa402c102827088a70eb404e80a11fa620849558aa3157e193c0218ce70881114603b807900ae01ec02a805905e22a944fa86d3048a2adc4108abf235213ec48c8960887f0e6421f84492cc910fe4a288f900ee01e402b807b00aa01641789653154910c626a861e87a71e0c53042bf9e760afc840878b0df233fc57e85912ab23bbcb2e42bf857e34521cfc7bf0f0a1d943b1880d10162a4417e858f067a31c44e142f1903e2b5a175c2eb06450b2e1d48d02858300343d48ce0842f059c2df41ed936e27f43748843040a0fa42414159877603ac91b932b0bd604f63128ac91eb1047e8e7800b0bd608dc06f84311ee201d419b966a81731fcc71240b3a2fa16fa012c11f0166009423a893319060fdc9d788450596162c34d844f2b9207b477d8c83275e0fdc422858b01660b2c0128475113e04dc54d8347087e1d4c4bb80b319064ebc16583f7108a162c23a80251146241c44288d312660d1c88a80b902b201f40d78adc816732f41a383f706d6008c08f847519064ebc422858b031602cc36f8c5119060d1c49986e2816732f41a383f706d6320c422818b0046262409e860501660e7c64183f7108a4ebc2c5847512660d1c45b88bd119a2214160904907a6114c3318158827b32f41a383f706d6320c422818b275e162c011813708ea25dc09e80c715362e64937967e827b0d1c65e83f706d604dc5cc8c8307ee21140c593af0b16008c23a8933068e481490188851146234c45e8907027a44543458450823f04dc64183f7108a047c32f8fca823f0f141ab8c83026e4ebc3b6876f07ee211408f86010b16447423a8933197a0d1c52b8b8f1732546429686fb040a26241b5818b110a228c45e89070e0d047e6418475026e295c5ba919511fe23349bb89bb07ee21149d78933197a0d1c56c821706d61814066845112ee047c1e84217804a320c9d7876f07ee21142c5911d08ea24cc1a38885114610fc46988eb120e25dc10b82f1017207b4b06445199064ddc1fb8845275e24cc1a38605019a25dc0ac81af0ff9047e2288453023e461a3fed5c92a021ff408f49bb99060fdc09b88450cbe3a823a9cc8307ee211434893af0b1611d449983470ea626ea56ed1392b910bc61fb834707a249c41789138937710fc4bb48e98da62dea400ca9b14ae2f023a9c663209a07b493845058bb23d9a21fc2cb11d2141215ac4e527a506061ab8753228904de21f8181026e11d44998c8307ee20f41a38f65275e21143b6858b0cfe0ad436f8801040a00941658ed52016228c475815304c22bd410b8a6d03da45a4a4e4801887e0ad41fb8cbd068e0dac01186df190621149d7858b1eca) (q (ReplayFast.packedGroup 6 0x91c1028229045a0b4416e80d10df220b4a838b250c4a0f7c1a280c50876329448b852306d1034605c8079048e08a416e82d1045a003406883e529ce01fa068c81f008601e426e80b9048e08a4111822d02de269a05cc00d00f2207c0219405023e034412380b90de2527427284dd00ea1f340b2816702c2188c10f807f214220a441886532c4e41cc84d84631ef1034603c800d023e208440f8043280a119c3b680d1293a13944c68075105220c43298167025a05666ff8832825b01fc227814f104254247bc853b1dd103463b68079001a047c410881f0086501423386270c3e0314414882d1062194c37f919b22fa3e2433d9243127e16542b881c503720f5c00d8609093201fc6b68e21124e040cae18a1715122244068411f903e010ca02811f025a19eca4e85952cd904b6410881f008650144c6882d10624c540968cc30c4e2fcc05f88331f5219d2096c4e50dee4c4a08fc81f0086091c11280b90de2527426e81651a4502e69cf86f8801b01e4410881f0086003412380b9280a095c31e88330aca01d408f80ed044a05640b281c32af5047e410881f008601e400680b9280a18f4419856504ae091c1218075045e269cb398167215a398a05cc079001a091c114822d05a2088c16e8bd914b6269a03cc821103e010c17b81ed025a1f04290807900e61e242f280b9106654dc3b495d300fe33fc8fd82d3059e047c029821914e20dec8b38a630115047e3a4881510560a4205cc2f703da04b46b787af0172208440f8761023e05b41f383e5087607141f486770cfe391c5d18b8517362d9c42c8ddd1ce9047e0f6812d0ec2467c2b682f70f8201e403985e50f121f0c3d780b9103e010c03f844f1796283c64182d90c3e189433f8203043218cc08f95cf1c41080e40f804301160884101825d07622a8216cc829105a20c440a833705ae0b641ba821880f30bdc0f6812d1ade1ebc05c8821103e010ca02820d0aca467c3b085eb00ea330c07494b700fe01e46308b1d16322c8c18f8a10825b07b417b8821103e010c2e48649280a198c41986750ec612ac2ee812c8cc707b417b8649295e207c02194050b9201fc22780b922c2467c2f58a9d198603a4414882d0432202c319876d1c42566c61e46498f1229743b29161059e2044413880e8b93207c02190071abe29d4a5781670cf616fc0ce85ea83db02e40f68ba8876f2d0c74f8ae6863f376c67b8a391cea2bba0f6c0ff103e536c17b8043172a172418f8eeb1422283c62e94bd190607b425d8841108619fc1f486270c3e194c05995c2863f1d248e789b3076e0cec3cd831f00a2345a2e4c821103e2e5407f94db0cc601fc324867f108217245014649903e536c410869d0c923baa34ec0ff103e536c410869d10ba10ec2e48a0310860fa41ef96451e462c9436089b7185e3b6a360c0ff13991a7607f881f29b6010c5088a0f1d8652f464186e90976210c10286270c3e0fa479186530165198e410881f29b63184324ca110b93376c76d42f78172208440f88930b92015401a80b9103e2084449864900861a743318653192e3a7c08080f50b861dfc630844f277a28445078a13142a537c27d84f71bbe320c7488e530bb2292c5d18b9326ae46ac8a882f723c5170e410881f00861b04039856527c6510c71788331f16170c2cf8c1b0c4e2f1405f46c19042207cb34845908b624fcb5e856b2c251a7640f80430cfe1a8c3398c6100fe56346e196688ce7284450a8cf71ca637b45cf8a39031d198e05c8821103e010c30f8173233e584a05cc81f0086002c23386a5017220a48bd919f1c5e19ec3c9898c80230044327842b24623bbc65b40118c9e0042326c41f1966085a0a2cfe100e902263b4876b1ee202240a28d6e8c67180c8e783b706761f0c327831e8bd7189c311864f233d177600d92d28487090c114821f038619cc03a80e3018516de39d87a51a45163e045933b0b172fb4a9183de8a5b21ac3a383ad09fa21ec9b1944500ea2174aa5819708f50bfe5908ce316962c2417f8b9a89eb103c49a44c98bea372a251c1bf2095120e1a68b3e88eb2cfc5d08b990da6316a229cbab17422e6458887b1226111060ee810f028d108e2078f9e87db0254a8485b687a30bf471442f1884a4facae64281806a0be475d828083d70f3c1ea817f227907a651a838110b900d654d8035103e2a3a01ac0351506208454d4039875231ec39f822b0846307a01bc643213d00d60f58a870bea1c1401b803500722a6c0f48a9f0c6e264c4cb894d181e33543898a8b0f5e2a4c07082f0873f01543428f3d108a199433382cd0afe05fc62842f18ec61a14a2f41e99536002c54b81eb150e17d401a803903d238da0f5ca9b0e0a010c0f582f1133633dc4968a11152638dc54b839f14ce217421d8037006a00e47ae935714de294403f439f8ca6362c6928a7685e300d401c863483d700dc01a803903d62a2c66a89cb121218d20f5ca9b006e00e439d8741152e40944b08c2f1a3e1c4440b91be82bf128c7e7415982ca030a04fc2b3055605a40af856300e9026e3c2800b10d230e4594815903d6026c04f885283d71e1443488530f7e1e143b18869182a31c20acc78510d230e40058b9910a2311c3b38c710e7e164c735409b80161e144348b6510a6002c434901f16ea13245d086d30f0a30e459487d7082a) (ReplayFast.packedGroup 6 0x3ada1d8c03513210dce01a90128687015478c433980aa51da196c0551d6500ae02a802a864f00d402a9070860b015420542ff80aa00d485442f7806a0c9a179c055006a5a32170c03500aa40aa16cc03524dd0b5602a885e859f0154a0542c3806a01544ec42a7806a01549eb4265806a413212bc055006a41fa123c03525d9090e01a80551579089e01a8834844700d402a9150843700d4699420f806a4262101c035221507b601a80552255059601a8aa882c300d47874159806a458a0a2c0351105002601a8008826f00d443f412d806a21e2095c03510f9047e01a8876822f00d402a8bbe820700d402a88aa81eb015401a88a681cb00d402a888681a300d402a88a0810700d402a80828183015444240bf80aa228a031c05500c502e602a889e816701545f0408980aa359a03cc0352029010e01a8874808301545e1400d9042207c021800d24ae193c03c80b9016601045718089018202fc068867f0c3e188c26a80ed011601d47b882a90442083ca6a40d1903e208400680b30082045c021925715c6193c03c80b9011202fc060812b1dd203945be8b7b15d62c1417980d11ba9039640f8821001a02cc02081170086495c571864f00f202e404480bf01823ba474f8aef15e22b7c6ea8d3101a31ebc2e4807e817f03d405f88928183208440f8043001a193c03c80b900820224059874d076220ec43880c120d65014b448f711c125714113843505a60de43fb8bd90c3a4272060c821103e010c006864f0e9a01041d8883b016601e405c808910e22b8c92b861f0c461354076808b00ea3dc415487170aaa577c03f8d6d0f5e08e41a68bcb0a5e28446ef8ddb071e045c1cd8aeb15de2bc436987150c5a316a044c6a52cba0c147f6404180aa02cc410881f0086003432780b900f2495c020808900161a947f680d1018a42846b695bf06e621742b5810322fa284450b86771236377c44886c507120e1c87c84db0e420694b028954811301040598821103e010c0069257011221c407a88931e9e02fe74f8c968113015440f88210086003492b80b3008202241a2874d00f2223c7748103017e2d2c5198b4d168e2b94369810115963edc03f85c90f5e35bc42c81a51422377c67b88e307164e7496340bf8802112432792570c02208440f80bf15d614dc0eb84f2817f015401a840108920d146928e9f1422283c61e8a2315de2bc448d8ddf19061de43bd802b1eca1e746b340898e9a2c746ac8b17111e3a7c57040418166207c021800d24ae010433f86a505fe0224b1680f51ab2099423e40899042207c0218041280a01e4352821900fe0aac835867f01663dc46af8089100a2f643d78d6f1b6219b4338825d29560fa41a18a3b2c7a10ec06180df1c8e3ba2020c0b3103e010c006864f017201e492b8623018a02fc06080d11ada2174051807f103e2844507891b1bbe38143fc84210081034640f80430c9a0512060cd592c5a14dc07a40bf903e010c006864f0c4602cc03c92570016086403f85c91ade05b49e490368167207c021800d0c9e02e403c925701ca02cc05f821900fe508c06086230b8616fc8be87470f35030603c881f0086003432780b90166039492b80bf043201fca1189c72caa116449f856b087619fc83594052d125afca9b8d590f5e1db49648ba317360b0c58940bf81660394410881f0086003432780b900f2495c31993d1112602fca02833512e6325c0808acb00fe508c4e3965508761164707893f1bbe5afc508928a817f039440f88210086003492b80790c66193c05993d10e9a187c31185c32b7e01fc0b5856b089e28445078e651bbe04dc02695ac8167207c021800d0c9e02e404780b281731a8c65b40b381ca207c4108043001a495c32783ad2556224c5718c9700f202e403f8a31103e02cc5088ddf0ff60e745858b091c062c3a05cc81f0086193c1d692ab01ca495c2078f230b86552cb2294050c3a0f9416f8221136a05ba059c81f10ba05ac42c843b1e461ebcb228cf080f3207c021800d0c9e01e405980b9001a207c059804324ae15e405f867f018102fe40f80430c9e19e4039861f0c46527426a933b017e4c5c15382210b1502ce410881f0086003492b857900f21d1c32786790166223c7e9821909de0344060867f02b2187a060c0ff01822102068c747103e010c32780950bc2350c12e8c0b243603442a384d502de0a9c8f9963c81a3178428485c502de203c16f963c8167003403c8747103e010c327867900de01cc059833910d6473c027821900fe508c4e381e1065a24fc2f089d3102502ce40f8043001a495c2bc80ff0c9e02cc060d51b13f902ce42088430cfe0fa4ae180b30c4502e61d692aa80f315e440f84670086003492b9649141e320c508891b1d861e8ca8f821b14f6193c33c807329b601e46ac950f0bce388c4218345284619fc30f86230b7e12ec06084d5018a45f405f83b9054e20ec500848505c608141b486ed072a2c2203cc81f1042119c02192571126547c327867900e62b8c64b8e9f01ea0eb4a228e2306ee0dd433f82210c3e1354045400d903e010c03c800d08ce02e4068876d0f320b8416a82df1752047c1ba837b105e0eb453f84dd0b1d047e53d8b25023e0f9403f8bcb026e283a08fcb25029e047c384807e823f0f7c21d8ca514f6276cb1440d18172003403c881f0086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c0da831f0c620dfc00b810129ae03c457084490db6102a00bd58d1422377c67b8ce71d9e0c7c318837f01ee238c50a8e53002e0794afe862f04121a046f68a2d16322844767880700f108261838b8883cb005c0f28209014618f4369863e863f2de45be8b69168e2e0458e922b0d02112415183a315d6253c07b8b0503cb0eec0f241b580162084006881f012e06d418f8b7916d21b0434090b1129d0c7e005800d012e35b42d0882119ce207cac68a151ca6283c4a68a1119ee0c7c5258b8916de2d344898681128604146f684ce863f002c04b81b5001a35b42d0882119ce207cac68a151ca6284467b8ddf1d9e1b6c36c86d304661a8485896ef298508ce2cd8b6d148e2e1c265891325ba368c0828372836b01fc410800d19ce207cac68a1119ee377ca6b831f2192405c36986a10465004600580671042207cac68a111bbe06d404b835500220c7e7378b7c8023284467b832d0016377c04b807f10420d5428e8a171122284c7488ddb00221ec41be8d91063e46ec3b68aeb10ae0e6c1f49198863f28547298a110cfe289418f8ea715d50df61db8b5886ab194c1d994e92472213426940118016208492b8010865b0034410881f168e2d245a690db1cba2d0c572864f06fa0ecc26941b58016019c410800d103e563450b889114263a44507894d1422246c41e81b511c6010c51f8b7916fa2d1c5c086c1163a1b4c3d884490726495c93d830116b2364419c857f0d061992021c821001a207cac68a11036a238c67b804308924dac3698d5d1696495c5a140439042003440f958d142206d450b8891141e238c67b832d00860dfc4c38a328087238c67b8ddf1236003440f804306aa2e245a68881054607d4082811f095a26521aaccf71bbe1b6c36c811f020a0cbe9c08636865b207cb638b2324ae357458c404380860e541c98aff16922d3486d86d316860d545a540439c1e18044a68387071207d4083810500862d245a690db0da62ff45a18b4b06aa2bfa021c8b724f60c0404480d906ce0da41f5804317121a0c8c4866502ae12bc09b88d280872ff402141b5ab1a285c4488a151ca628446ef891b141e06d419785f50bf217dc5218b891692354c5c6888105460e4c19687b1049618b493d83010ba2047c04486c90afa16ca197ca3f16f22df45a38b811f4e17f4224888105460e4c3d8824b24f6047c09b88c3060202242eb8683127a3a940e7810886030ffc73e4067904200340338ce7286611fa0dacb1d0bea2c7a033c06710ce002c0068821103e0c043d78a7b286640140da83cb082a025c39489d708b2143c88b833f0336272424f87b107720ef45be41b580fe316c00688670016019c1808a7b28660cbc40f84470f622dbc0da95e6888f002c41e8b9f0da619320dac81f10420034433800b00ce0c0453d9433065e1b0450881b519ee36ba197d0690e86248a033c8670876113c033807e86032084006881f242a218c5088ecf19ee0c040da8daf16f21b04915869d16390c0640f830129b650cc7978b6e8603219c410800d103e0c04afe8b710e8241a2180c3010d5a3bbc63887a110a506d6005818f142a394c4338821088e0c0433f81b515d637b41dc846b16b10c06a388850836b1a7436f86010016063c5088867001a207c0da90631e62214c60a867919fe2c943398034836b002c433881f191a1e7c07087a1033e066c0ca91d1206a207c070860119ee3b3c00681b5093e0c0419783cb0e86118ca8481c10ae618bc30584f1097612e437f821f01851a7643383ad187233bca488c8c888f219c0058821001a207ca6d90050cfe1b0422383ad187252445e744478c02284476796c70d3a1b8c5c480f11e9e111a371ca1119ee1b4ca0780348d8323a45be469d8d3a2c2c584888d160d1a76507894d1422377c48d8395189a2ff41c48b891726041433987351bf519e62ce877c817730bc5e880ba89db2e245d184ed0a1326845018a110cce19946308508805751046ef802a8cc7047c044460996062ba45b4860916ad19365cb800b1735192607a80888c7f339c5258b6f169a13cc585463d97262d2c58483a3164117762ee8b128c1313ec1228101073a35cc72d899b10324a8a2f5c5f51b050ae6005882116f62e1458e8aeb072e18245a384490bd63afc200811b057118261cb88210fae11948e7858b160917ae5c285371639179e5d18b9b17222cac36985f52ccd17969888bec8b93284440c8f0084af495c40f800d1042095c2e445dd970a2d9c57c8a29165517265828b0716162c3c00a8b008b8b2df45c48af1020200c22e1c4e52845095e92b82611042207c27c87b114a62e040c78b632a4a537c080839d008a095c4d288c51be913e612288591422377c67b8ddb0e1e3ccc38988171032057451f8b5915d60e7429792410e16115407c84f880ab015440045bf80aa3142294c0551ff900d601a85288b2b00d402a89668b1f00d402a88a4869f01541a7458b806a1f522bcc03500aa29ca0dec055006a06f21b7c03506dd05c601a81708acf00d402a898a842b015410a455580aa18fa2a3c055194514ee01a8cf889f300d402a84f8803f00d402a801e800b015401a80048a4700d402a911e8a4300d402a92488a1301544f444f380aa00d45ee44db80aa3f72255c055006a3ce223ec0552329119e02a8566886b00d46c3440b80aa) (ReplayFast.packedGroup 6 0xf84508843b1bbe33dc197413b8d0a019a070c2a900e901b61a285f5072e040408c8e5d014644a401889930da61ec4641894d073d007600b80670bea1a148aa807f003a29346d6401d903e019c3428a4b00da180400b85f508ca002c578865301422d7c92b8fd3172600743b78e231fa222bc3d785530ec6297453e8ccf1509028634280a1132633dc64189ad1422211435a853a81430d1434280a30bea45347ec8a35254202845078a151906394c7b286b520f2435a050c105068a217417c81250702040c48d88bb025607bc907836908120362036c01700ce17d41a28465001a002c410881f0aba02840708a4b16de2d7c051806d013a05c4a9a8ed91b464dd403c84a710ba3be417c8125123633dc7ec8a3502062a941c0812b080e07bc1b24125935a0a02070c46501c217d468c810b2bfa2d5c67b87f52dde284475d891108aa0592085c09d0bea34641a28fb7014605c468286db0da601e40958ef905f2040a070c5f5023201b432c8609239e0f62050c00d0016157400b80670bea0d141ab8465103e02843a38fd322aa01fc1de80a30da603846db8b6d16e2049413c40e1801a002c2ae817115d22bcc57791431b45028e2fa933912ee238c22b89931356283c72e828081431494006800b0aba005c03385f5068a208440f842d01421b7c701876f2b3e226c5258fd1210e222406687aa8143002c006855d002e019c2fa834508ca207c0508a4b16de2e4c03c806d0e8259240b880e11599028600b800d104210b400585250aba019c2fa83450f6238dc6b28a11141e28541fb8ecf19ee238c7d38e5300fe1b6c119826d006a0492033c01708ca00340058821103e2e245c8806719ce15745b58db717162bb40b88da3097602842928fd3171a1ec4701803510b102865c48b5b0de6371c4d78b8680cf003440f8b89002e20840338b5b0de613ec0508b870e761e6c576805114523d745058b068143003440f8b8900ce2d6c27d88210de6005c36990d11d321ebc301813b160e194c1494067802e002c0068b91103e2e24232864f24ae2e1c7018b8d1fa6473c0c08aed160e162c1228e3f2409005e006881f002e2c7c1d68067014249942db8b8713322e243698b5b13e213ec5768fbb1d32265c3d78c0f0c0635fc58340a18016003400b8b91103e2e244108ce716d60284104899319ee318c64182a68143003400b8b6b001615744108ce7163e019c1d68b91103e2e247e9852d15da2e1c6d786d31b81019e005800d1722207c5c48821171a1bcc70180a1170d005e005881f0bea005c03380a314d2042c0b58e5d031e05743d8865315e105ae40f899319ee2534508816b081e5092085c01700ce002c40f80a314d217d4232800d0aba042c6d6899319ee318c66985088217207c005801700ce00342ae80a314d217d4232818f0f62292c2768b6f02e233dc30788d9018a01dcaa5840f03b5028e0058067075a17d440f8859142233dc0518ba31aba39745b38af902161954078818682bb002c1d6881f01e22ef457886a104ad03c6995963b01d62b4461140a3801a002c0338859142233dc50785f5006236b44ca837f031e028c03b923901d6194c86e94e880ef2534641855d1082211433386650eee1dd40bf84a90b5a018c03b40a39b5a207c5de815d01431a8421f4067875a20843eb80671fa64aac32780a3014221640188a0f06fe04042ca87de814700340058067075a4aac327855d1fa617d457c81011cba310c4c98cf719ea2534508840f20f50286006800b00ce0eb4955864f0aba02841f4840f108a081c03f40a181e21ebc03383ad2556193c435954b06ea03140cc80a301921db405081b5ac8a1d92051c067075a4aac3278fd30bea2ba40518488833309a40648b7081e300340058067075a4aac327855d1fa61d1c43585f5104213f498a887b288a01d4aa58199212e126426b843b1ebe310c5d4852d0fbd019e43583ad0bea00340058821103e019c5d1868501e206d44d58a0f0d962174af381c91e3906d63d7881f00162e8c0518b9c81e3292c3eb85c510b204644f88a0f0ace2dba033c7d70bea002c03388591422283c67b8d5d1cba2d9c51b8ae713e216545ab406790d60eb42fa800b0f5e019c5b38b610d0a028c4d58a0f18c2217403f843b081e0fba051c685012f320c4a6936e80cf21ac1d685f51aba5bbc4c9843b089e253403f8bcd0846340c207814f1ef20f7c33581ff05a20adc2a98fac802f17d4005881f16562c8c3428011002e2c646ae96ef132633dc227894d142201fc332885920f6154c59287af08263eb200bc7d70d0a17d42928fd315c2040472e899319ee00c46218d19129a26b43dd845701ca199450e898125cd00460058b2b103e2c8c6ac9117164e21647df8a0f1632495c3a0866f1635002e410800d103e002c008881910360d141a6807f012e078c58e9117163e21645088cf71bb6357472e8b1915c2195400b93d12c49005e008834d00fe025c1a28821163a003458f881f0016445c42c8a1119ee397457081e31036357458c8655142a394c76780a30e9a005c58d86810fc9005e008834d00fe025c1a28821001a078c58e881b103e002c88b8b2710b2284467b8d5d1632028c3a68b1f1cba2b8402683bb0caa495c73b8b2101220b6c11c83408023002c410800d103e019cac68a111d9e377c67b801119ce)) (q (ReplayFast.packedGroup 6 0x15c0068b910bea005cada96ef16ce2d546928a1100ce495c2f34011800a046402b800b002e003440f801114662d245a68a6d0bea004c5a28171021600a458b8509018a0ecc67b837721b60fa45a1815b108a19543a38a071ca61f92009c00d002e002c0088a6d103e2d345a48a33000a046402b88210c02194c0338b17068a02840218b430fae495c1768b4b15fe08441ca83f308420dbc1628e4a8023001402b80171042207c2248d251422283c67b8ddb1906004c033806d0d0a355c0088a2b1646436c58c925705da2c8457d8411069d01b603380050ca6003458f8d571caa14da033c0050ca6002c00680668027015c6928a0f190628447678005001600342ae8d311c8221146ab83e9080610140098b1f16d60ecc40183768027002c00b800d141e320c2ae884507d201fc4108ce7129a284476780050232199c332814f0afe0f844c18461034a004c0ab88d111a622ec06080d7004e1832009c00d001615744108ce7142233dc5078057103e0d440828977122605745b7400580ae002c00b800d1042207c774801319ce15740368aed15ca2ba451184491a4a1d5403d8a0f00ee0012036c101014636b46218cf708924dac519806d0a11004e00b882100163ba402b800d103e004c05180ef1d3e1a145a6806d162d004e00b882100163ba402b800d103e2bb45728af1144617d42248d250d0a5bbc50783b71906253492b86670cca2ef457785530da636fc9cd93391a622114009876d0ef20d442028763011235bc46681a502ad03be1ab8057002e003408080a31d3e28d467b8a1113d9028e74f8b4880af002c00b800d10422a645a38d25142a394c663882100162e140068017168e2a646928a0f1906355c58e811900ae44b4033d23901d604f4a7440579042002c5c2800d002e2d1c54c8d25141e320c6ab8b1d076625345088ecf16f2207c6738b69192a210442286670cca01fc3b683e9029e154c1f0898307ca0ddc1ba8d4308c2031416881ff038206dc61386130a3e3cfc25d95ab135e591200bc00d0016208440f801716f22df454c8b8500ae04640338c83129a028c0c7889301e2339c664866520061db45bf855316b203bc3b195ab0caa1d0402685bb13a503c6006800b1042005c5c2881f16fa015c08c80a3031e1ec442c8a151ca6284c7488a111bbe224c0338c8307722a645bc8a3f08ca44b492b80f116b22c742ec8e73068a3d9488e88370d9a1dd4294807d22360e541a140a380ce015c08c88210016005c5c2800d15322de43eb8fd3027627c40518b1c827728fc2b38b688147019c02b8119103e208400b8b7d225a1e6c8e7873b160a10845bd406780ae0ee408c88210016005c5c2800d1532207c5be8b79141e318442e885900fe10ec5bf87af0f62063c4358fd300ce0fa4a118413108a1e1c7d689fd0aa645842c8859312964384332882d0c3e339a033ccf1055630641f084991ef207747d68c9100e9015e410801700ae2c741d680a310d6019c5078c6110ba01fc21d840f1c020f82051c8210016003454c881f16fa2e0444990030d4210fc5ac40679906208400b8057163a0eb40058b85001a2a6440f80670146193c6738b690a5a1b046cf40a380ce208400b8057163a0eb40058b85001a2a6440f8b7d0cb249942db8841108a1db45bf83e90c660dd458296451d5a13e2033c86b1042005c02b8b1d075a002c5c2800d1532207c5be91cf255620ec582873b09f22dfc3d78841108a1db41f489eb0ec9015e00b882115d6002c5c2800d1532207c5be8b7906ae0e5c02b806718c6320c91586b516d2495c32782b91125019e410800d002e2de40058b8522aa01fc40f8b7d141e217442c843b16fe1ebc3d88d8d18322e0412f886b0e8e019c8e78c75067615144094067802e208440f8b7d001a002c5c28a0f10b21ec45c08b7922aa01fc3d7885d08762dfc678834506ae2a642328b05141a402c5bd82111c96101c1b740579042003400b8b7900162e148aa807f15d60e5c1a283571532207c5be8a3f16b2400c5c0801d10b22dfc3d78d8d1abe015c8e7822f160a402c02286c116f625ec108872f16d2383447b40579042003400b8b7900162e148aa807f147e207c5be8a9915d62d6400e88590f5e217421d8b7f19e20a6c8018b811abe363477c82f919d6040c1cb834506ae20a441686590c664e2c1178b050626402c122804504ea1b045bd88f712ee084445a8264803b0e5c1a28a11141e28546ef8c831ca6490435a8845048e11547b0824d0a5d005e006800b1042207c00b835700ce00745d180a300ae2be409d94b300a217747ae823918ea18e202bc6530caa15745bb8b672966400c18e805711ae2eb2051c00b003a019c00b8357001a208440f80a316ce04ec57c8fd3144e284450a8ecf19ee179c72992570e8215743f28b768277002c40f8ba30bea0d1472e899318c648ac5bb92571fbe2e6a051cba30bea0d5c29284fb21b6434467b8b9b1422028c2ee91cf144d028e7d18a26803b007403385f51a32005c1a28fb708ca04ec0b5837f020e04140c082f9020604ac36d80a28303284450788e3190625347d386db10822114332812b0812101c2bf80b882d7005c00e8067027617d41a2915500fe05744bb88e511c6283c4858a03149105762fa815d1326283c9dd863682bb17d4641894d108a199c1f4814f20f6) (ReplayFast.packedGroup 6 0x2fcc9f18f2482b7006c3958ce109c6424c02b92470fba3e64893864f0dfe0c6402780e3032e21540fc887305120a1424a40578e56449c328864f28e633843d2804f02b6015c0c883e11e4906460ca81910fb9015e0ad872b19c21e54893864f00361e9402784e318ca3e6432894730dfe424c3b68a8121161f747c480e3032e0adc2868d1b00ae2cec0e2828f1b0209a419d849b04f61fb4392428f9e8257920e2cb2b170a2be40808aca82b71cac67087950f4a25b400d8f9909c6319489386510c9e424c37f876d087607fc3ee80e30a1a40c40ad80870ae60714845415baa1245ac0ad41ff8cfe55fc5d7404f833a40d43ee401b8e56449c32884e30dfe338400d896d0f4a1e0c027822503fe53e40adc15b0c4e40d4910415ba2fa0f5c1f2404f8e56338400d87830f4a449c328864f28e6138c83a80ed1986189c81a81951ed23c9200dc72b28e6449c3278ce10036323427190931dde189c076878b0f3e194402781f90dfe056c439941d2a31056e07683c1141a065c1eb917d1dde0f941f6857110663c9200dc72b224e194402781f90c9e51cc27190930dfe338400d822502b624ac3c6886d01da189c81a819b032a0ddc061828f05820f441e18f1102290a3e76f944d09360f0a0fcc4e30e56338414790310b6a588a0adc72b09c61bfc112909319c2491c18c862717e640c4045401b8e56449c328804f09c6424c37f8ce103f241d4506801b0582491c18c815a85831cac893864f09c6338416082db0e4a144460e42db8f92588c38e854a8597187c31184df01c601d215cc33b1e8e023a153c3d107c50a4e27294231e5505664d68a0314223aec3648841108a05642c282ce85230ebc7c08f150c9603dc952428d908221149bc82cd0b1216fa140c24d088a0e1a13fc5d92bf109e61a291fc84db0ed47ca4269892a1ffc24c425f83aa387a12ec4491071096e3b293231021095e12d825d06160c347e342478d2a28445078a151d9e394c6828246815f02bc0be8156848f1b2c0eb8594848349fc50742379cb231820f3c19703cd08ce6e58466842f264c67b8c631422368c30784c30a4505a60b483e0841b283c4a68a111d9e1a34307817d0ccd08263db82410a5d08062d580f52cb107be4cb8cf71d2226b42bc87732369061e3698ab91bdd051e0b286ce828b479424c40cd819a0354331413b828a23ca00cc38319a9001e80f80070032212c3c58bcf0f2203b47d7862709d2006c0478bf882630eac776412f88a62cfa00cc007190a109442b94330cfe04bc5d54015884a407ca198c85002a0064a628eef055650ec8778481051a347200cd01f0f162f3c3c88fbd01da023c2408a1f2c8a4c72003d433190a001c5d58b6517421ec442c9003142619fc74894292989005635282172b99001e00a901f286632140038051107a295c5d58b6517422e3c2ec87b12006216433f86870d06284c7488d91058e1f9c3b680bf0626215c4e8842709161e0436f874f272e5462003c01500a250cc64286a5000e215c3b68bab16ca2e849348b3e800f407ca198c85000e0824a8c8427091e122c9cb4015990a006464280a3286604c409d8b65286632145c18b99002a08240038b8e827750cc5d04131a8662e84a198b65286634345c1412f96ca400c5d040a3a03e50cc32380a30262061c77786ad0d4a213409d812f2a3104ee155953713ae2ad42b488230fa504c680f8647014650cc10094c5082a3bbc35686a503de0aac09880df190e0f7c2438481028d04c632384d50a1608dc92796a5027604c42a442018c8e08cca198b3e830f407c0519433298a04bc0bac21909dd04be1da901f286604bc42b861f0c46123c63884d909ca164406f876919fe0804aa28290825f0ed4106901f28661abc77786ad03de213419a81750c3a037c11b8187127e1b0ca8b83092d6a4f340978640830f043c74481c50c82208c0c342378a2a3c320bac335076a493c220817510ca137425a876919fe208c3a791fb052108ce1e2820d04320ed402681e5179e08ccae691f518e108ce35681ef2d4a08cc927814909aa321a119c0df0a1618620f2c0e903c9083635282372c6657342b28c70826b109409a8856841350cc3c58f3b0df2139426e8c710bb62ad48ba82d11ddd07de3578cde82ef1ab477786a5283e05dc69c41ef8d5a3bbc35282a9091907961da84b08377097c8fd87c30ec9039e02683af01ce185a0a5c1b30376052a004c00912ad078e14a82d7052d06e67e481c30d8a06e40a541db8f6e0c5a0dbc7b5022d061e25b81868333172442d418f941a1f6a0c3c5152b5506060f981f705f505ae8ae84e5011d05761ce8bfc82b73b5c313413d98e25332050c0a10aad04ee93c86c2822306bc333410b81d63bbc42680f1875e520a077c08b0c45028e42595dd179d02864b78116812303ac1d7822b06f101b6272806c80ff03b432b807480f703a40d1407794f62e9a036c7970e0501a610e82ca80cf03fc420405780360244a0282b7041a189c93c8561283e0674a118438808705bc33d401780f22172009c11101850046335866904ca1a1c05c400d91e2040a005d6db1621001640f8821001a002c00b8057000a00445d18b55172256d469285f52dde284450a8b671d9e33dc7298655002615745bb806904fe36743f280f70392031441781468027002c008881f1746))) (q (q (ReplayFast.packedGroup 6 0x155e429885109f231c2148c44f078a0fcc1488f9c8a9b1224abe804e8a8f42cc6ff96210a3915161d8846f1b5514ee3288cb687330fcc1ff83b108de360c00083010493099405c41cf83aa073c3244151929a24cc7e281511f2d057e2c081cf0d8e045c0af866481cb256c4af812d0492039204bc68b0bde025a194c399080108ce2f6823285d70bac194405b80ba016a000c349000114ce40d866484bf1a6c12f4393a74a0e4a296c06f17ed148e32f86b68a43197c359451f8cbe15ba027c67b009d147633b804e82df05bc02745158cda013a289c6a3009d1446353804e8a1f1aac027450d8ce2013a0b3c167009d05b60b6804e8a171a9402744fd8ac2013a27cc6a9009d13b635e804e89d315ac02744d38d76013a265c56d009d0eb62b2804e842f1a641d642158bea085a02dc05b042900ae224802a800300042a3420988aa08220ded2e90379130e3458fd681e71ce407944b98d0a34c2106c5ef04190ae63a582b8896f0e64857413d8e7e44fa066c0730279008e01180cc896b24d4465410d8e8a043201fc739007d009e0138520882f01cc20b41e58ca20792258c7c5118112b62c88e14894f1d14ab1409f8566027a24fc6ad23e912363c79272891712cc29944898cea013a0d4c1a902c9121e33e804e89070fb473983c2843709dc1d187b107fe0ecc23589390be2086c487895b0a0616a48bc447fa14211bc27783b107e631841f589871bca283c50b8933112210b41e7830108e202d415e81f1034d11d634a8eb086ff321c1bf429187d64222002c005052111be0028f2080170014005412f800a04ba236c00509050156002805488d7001423a4467800a3662231c0051c9d114e00291f6889b00148af4447800a5212222c0052d61110600296d4887f0014a6c43bf800a0efa21cc0050cb910c6002952e885b0014aa94423800a4862210c0051c21104600294c48817001481f4405800a3522200c00516210ffe0028a5687e700145a943ef800a21ca1e0c00507810fb60028baa87b3001443643d7800a21ba1e5c005175d0f0e0028b64877b001432d43bb800a2e0a1d9c00516e90ec60028b2885f7001457b428d800a2092145c0050ead09de0028b98848f00141468baf08ca21bc692800516ea1a5469884ef04be295c3eb8a11141e28541238ec31d9e23e46418e53009e355c42088451b661b2c3648b290eda100c57b81c908da172c2c28717016616fc17d88970dbe1b9425d915f04ee42ecb37864b0a262c4440a80dd05163e02146c005175e2dd434a8a570fae2e0c2f6825f1a6213bc1d8804f076e100c1d980710aee159404487cf174234641dc8a11141e0b547678c83051a489a1dcc64505f203d21dbc69513790ece002869514ae11941df84032cae10ec42e8dfb142228547678e53244e161c36485270b520c2a1d8c7d7048e349212fc40504bd0eb63bc94511fde26ac8a540ef811603ba1d1c005174103be077854d0c490e6e2a9866886e70dcca3f4395800a47745a94267800a2e0c5b28b2904ce2e621c9c765013e1d8a1bfc0db01850df60028ba686e751ec2ce82ed2766512c98b93f086df19448934263873a26c2016c263005905160a2849c86ab0b84008c0110d0619a21a8c4fb0a310d3e02291a2869b0d141d843419172042218bc345072634944c38d831bca2844507837f03ea246c4a686670cca02d40d684af02562344057831702ad0cde3f9884d1e5a3bba197c7631772158c54e8074865b5144507431f9ed601d218ec1cf089a11ca13eceef04f90b8e19b82e286334184044418ba3021b2c044818b062f0ffc1b3430b81664d2a184c7830eca39ec3b19161292d02c6058910e860f194484f42fb98c626e43058615102e17cc06b88bd01820b2416686ec84ef43cc365804908de09da176c0eb29e10b6e42b82cb87be0aac77742c1869604aa15bc0251fd50a3e38787130db2140a0fec1fd0ec50a26799820e82f7175c0bd4285881e0dec1bb83a9046105de3578176850703fc9ad427d88620b2a13dc40110720d144734271804a4dc204fc2b10556027c49f855f22d609c20ffc4590e3107e63ba8648838b1de40594197991e03ba0c8d1c501ea11f20c4c03d01cf1944073922882b71ba41af88428287364c127405783120c12027c005171d010e1da80db0285006e3958ce10eda449c327801b1f32010c3c5920902b6038c3ee804f087607fa027c15b0e56338400d80432412013c3c1878d0f16138c893864f0dfe1db4436805682b71cac67080430f06138c818875b03f1015e0c88f9901c61f740cd81ff032e4c346b6404380363e642718c650e56449c328864f212633843b68057248e1f748be815b038a038c143804307c20fa45d7884313fa317403b885880871cac893864f09c6006c632909319c2015c92387dd1f320714071828702b62fcc02194730ca21db421d885d1422283c6ef8c832b5a3f2c42041c582b61cac893865109c6006c6328ce12126015c92387dd22fa3e648188df303f2013c77885c10fa20f8a0adc15b0876006c2718c651f321cac670909300ae491c3ee91270ca245f4a39876d260607e4071807517e60a1c9f18b3b1e8227ec0e241f980361cac27186ff0a1a07e413e8724832f1264141849a82b71cac893865109c6006c6328ce12126015c92387dd22fa193ca39815b00ea) (ReplayFast.packedGroup 6 0xf0c13b84c702b60f2c1ff83bb00f626b44d589a919ee320c62e85a7240a3d9442e82f901660e0408b826989ee18d203dc46f0afe00b403d81df0b4101ee237857f072e00b4005815b07620e4419d805907860f2c13682c507761db4134843b0a3201ea162c76d0722149c50e86cf039209a421d807b80f61682136c26d072211bc005857f005a0cec0ad83cb0eda0fa42488c3d0b661e1c1be426d872211bc005857f072e00b419d805902b60f2c1e1876d04da0fa44218a0313fa281c67b8c5d1ca60b141dd885d08760e045f5863503924252162c39108de002c2bf8397005a0cec02c844d206a12ec323862901d21682136c46f001615fc016833b04da16820adc33b19be21a42da4059809a1d2c9cb82df053100b6016862b072e01641e183ed023209dc3b6800b04c211bc0ad8817058a17641be80a3076611342f892130dce1ec43da89bf12d23a342988507008e256444a42c5805a0e5c162415b805a0e5c162805907860fb4237800b072e00b42ec81190eda09840a6815b12c627745078d911df21ed403b80f501462254226965e82b711bc016839700b20f0c1d882770eda0df405183b3089a056a162c82308610abe49f82af1b35056e4dc8c6320fa4392096c107020a0152016c46f08ca002c130839704ee0ec402c83bb07860d141f683ff0eda0534267812d08ae3be40838a1114263b0c48d8ddf19ee3a441c78d930aa21ec412788ef11da056c48687e9064600b416286e906d644cc101455187da1db40ad87e0899f173c3da8e33194d05363b687b70b7a470a096c46f08ca002c130839704ee0ec402c83bb029a0d141f683ff02321db407a8117116e24340ad84bf099e17b42fb85f9025a082c37489b7138226e462e892113ba1fa417582c500ba4a7c1b544cf91be238c6018e9114221ba43f4821305d512fe08c811707760ffc232881706fa080c5e7810502f20594189c3bb24d61b3a0adc059078617641f6414d87860d141f683ff0eda0f2c0a68c5d1a3e3be465391c3022e056c1af820b1086280c18988e30bee17e402a4313902e080c082863082b70fb465380f5121a045c1e583c307fe1db40ad85590dde101c20489b905d602cc4ee85d50fd1056e1e583c307da04643b684c7097e056c02e920502ca281c2ec946282b703d41ff80890812210c5018ec312361ba41b586d707fe03d402a80cb011105364db89fd13b64814421835f08121bbc26380b3184a363c48787b7064502862fa83cb07da2104711906f1fa227f43d787b70f6a1b542a98c5d14fa3be42bb80a080cb0f2c1e1871f07d901661be846f00160e5c13b805907da0ec43b68391179e01943c981e50766056c287814c82b714941a283ff0eda17bc3408c410746208c1dd815b013a227410a894d099e25da0a6c1e503be01341f680db0626192c2e4814d27e618ec28e431389de0ffc1dd85ed18c211ac62d8a1114261ce467b8e91272e244c9508313020a1fa43f182030ba21edc08b41a383be143c06d415b9326283c42e837d07022f3c48981e507650166218873910460eec1f683cb1c0614941d883ff0eda01640ad89b9190648144218a55269e3d94031835f12ae3c0a0adc8171326283c6538ef910ba470c081838112ba408c31b40598f460f2c02683b1068a0fb43b68391210e0ecc328815b13ba283c42c8c6110ba1ebc277843b1f8e016414c8313066a1fa43d685cb0b3e15420adc9b91906056a06dc1671fea068c06d84cb009d0e5e2d683b1072e0bec237857103be16da2b8c58b07b20f2c1d885bb0eda11bc1c885cd141e320c012884309de0fa42b845cd8b160f6423783911b86126442e844f09de104c2db45c98c9625922e0c04d0e8a30c22ddc5ad001611bc1c883b1072e0bec2dd83c30e8a0dbc1d9858b0eda0f2c1ec8a5513fa31741be920903be2174630843b09de104c24c45bb87620e5c2d683ed0eda11bc1c8837d24121e2c1e583d90bb205e42d284650b761edc2e0884113fa281c62e8e531df217160b286cc8b8319fc34284e9021a013ca848f788b7708d4711885909d219fc5078025021a13ba0a3c3bb2542051a2dbd20906f916d6214826c8b6710ec2278495284613ba03dc3bb10ba30f450783e906c20fdc641875509de21041d981670cfe01ea2d6c78306f916a60b3807a8b433dc41be459b875a12222a4c10f03ba5ae40a584ed038d10ce32885cc829b192c0a68f07009e10cc74285488b2313a43b1458b8f160df2186c4510e960cec18681330f8a00fa2c4c74b067602542f0897d0265160630a84bb21461522086c167009d010e02684d7008604322bfc3b1072e0bea2bec74506dd15e63a294728ae707fc1f0457183fe126213ac045073a09d22b7cdb307e50ad673d873f06760ad437c453f8cca3fec365451ba8f61374323947b265616742919597032a08941bf404383be010a245c44f09dd005e1ff801707750cc639687c704aa0cc4392880f09161be2242d41d10a613e4a0f4259803625b4393856b284642442b7845b08b23a3c12c853f0a363bcc242880a8adf1c9c8488f1b0ad6063c1f081631a4515b612296d88ad7137437c45698e5a3dea2b3c3c307fe0eec8a6907905c1157e287855e8acb190c27190ff208a2a7451288c700e6148a2b1cc5d19520ee22b0c81b219e21622afc4f900e9157627684d3127d)) (q (ReplayFast.packedGroup 6 0xfc186845123f61d941be4047808e0df2040c3ad2b55011e04a83cb07da011c29283b1068a0ffc2bf800b029618ac411864b08620e8c36f83850f620ecc42c8a11141e376c6418025223a4ddc8eb8089017223fc4ac89530d2a118c1b0835f0372205c2f8820f049622d438a82a10102140a0dccecf11c65b14309414b877602541e583ed0afe002c023804d07620d14016846f07220a1c328857d04ee10c43b78739255a06e40a588410142388c4fe87af18ba0e0463084ee829719fc342826d0a3a052c49f4287877602541e583ed076215fc08c846f08ca0ecc2f6869502e2183ca9a83611c3e211464482de812b00b4237828718e2025442b40f38bde310204ac2af0afe002c023804d08de0e4404a8eef066a03cc16884a30e7234ba079c46f001615fc023809503ca0abc13b828707220b9c0ee80f30da60df49f48737074503ce237857f012a142c33f83b1068a03cc1dd85f52672238c1be8c5b087626842778e19066d0b9e777865118e20134b5a896503824cb4079c0a306f902561d982af04ee11bc143800b0afe011c1f683b1068a0e44173850f01e6123c0e4800b050e143c03a802d08de0e442bf8047009a0cd415780f31046128c066820504ee0e8c1f687b10c96152433f809510b224f450885cb1d863b3c6ed908d0b010256016846f06fa11ac04a8c3b127d03ce237800b050e143c03a8335055e31c42bf802d008e01341c883bb0bda0df4b3580f308d6128c1b7cc3b098902562878075012a1312079c04d0e724ab413696a5127e03cc74442e78cfe17bc2908c4103be067c1d18f15104603dc1dd821514690abe237828718e2002c2bf80470a4a0fb41d8811908ca0e4436f84a70e8a0dbc03a83b302f2077c157867f0a1e067c7c08f150c9603dc1dd8a35006a33dc16f9414855f45d41be428780e601c4023800b055e1ce414342af85ce11bc157857f0016011c016839107aa1d1427583bb09e2104423544f18bda14ec1d944eb80e2127c247849110ad128e8fd948a891f192c0268eb90b910f560398071008e0a1e143846f055e0b9c039800b0afe00b4023804d07224e5c247885685cf002c016804707da0ec41a2867f0d5a13e42cc859d076617bc17383a318823c2c13b42e7876615fc005804d005a1ce4411926d0a960eec13b84f1042a2362157c46f001615fc023804d07220abc33f86ad0b3216741d982e70e72208c956854b252e0eec278893f148a07740628f150382126420a84ef089e37ea173c2af0d5a0ecc27c85ef0b3a01c41be82e7001600b40238f0b08d50b9e23784151edd0abe237900506f906fe13683ad27c2013c24481bf055d011e023802d0afe11bc17383b307aa13ac42b8c7106fa028c1d68763009e128c24444eb808e00b417383b307aa1044277857f08de0df425ec3ed18c228547298a0f1266284467b844f078617641d8834507fe046423280a310ae0eec1f490d30bea4a847ec86cf20f20f3c0a3829d0a510f5602382e707660fb41e185d90afe11bc33f850b06fa028c1dd86c9135a26a467b8c5d03d10b9e1f682e7008e0f0c25683d506fa11bc00583c3076212b428784f900ea19fc3008345005a09b426284ef089e13ac14d84bd0ad2113427b44bd88de00b41e184ad09f2143c03a826d098a13bc25e8bca89ef28445078ecf126618541b083ce89d70f0c30085d907620d14016800b08de03349f4820504521ebc13b844d17963bdc5088a0f1d863b3c370908d0c291316155953703fe143463b44bd878612b427c850f00ea1ebc4eb8574895b17bc3408ded135a26ac4d48ecf129a3174305866510b20d8c26284bd0b5e3f3a1eac2e7008e00b4005846f07aa0df2213d413009d0f56300841104da17a442b8c71084e0eb42d193e1095a4bf427542e7808e0f0c1f6802d07460b9c27783d50821131e27481fe87ab19fc80142e7878617641d187b1107a0ec41a283ff001609842378465089e429c77b8a11141e284c1be8ecf1bb624cc74880071e6639cc16382e707660f541e7817f06c2131c349918b0c29131e1a187b306710b9e3f382c705ce314c1914397843e055e129946a8007000c0ab404787960ec42bf846f08ca011c005438198da4e943b184e909960eb40ff893f284605a20dbc7b7036d0d8e8e18ef9036e21620fcc32d0d9a24f44d589a90f6e1ed46418c5d223a210477c81f8865b3d9434d919685bf470c77c88590f6a0592023c3ed07860ffc08c826105be176402386cf135626a46418c5d2666169c88e91c30106045c48a80b305d61dd434c89f685bf434c70e8f64808f176416f89fd1352276c4b0911d1bda174c05980b90d2a14a444b890f12a601f402383231c4e3d9a16fcc5d2666169c8e1816484db1f242c8409384da1d8a01fc03f01261622162c7631abe09b61d6807482b71d8c1be40db82da35bc1c9407b90b2369c364402d80f611bc005857f005a056c1e58397076209dc3b680db04da0eca06dc46f001615fc016815b07960ec41c8833b0eda0df43c38f7103be16cc61e885d07d20fdc50784ef28a2144406d41ed88aa115c0f6426d8d2a29545018ec31d9e182c30a881706c61bb203dc39108de002c2bf8397005a0cec02c844d0976056c1e5876d00f6191c2d0807103be03a42d9862910ba0cb4288407b872211bc005857f072e00b41d8833b00b2) (q (ReplayFast.packedGroup 6 0x3f6078813f0a1602ac00590a11ada0fcc1d884ef07d625246108a1105f6246c7ad90fc815704fc078814106fa09dc07e864702320ec41f987f307de1e14005843f1a4a0d1450780ab0aee507c18682ab03ba062e8428e0d0802081417140ab80160fcc1d88d25142e224418083451422246c93d83ff0c020e64044840505b2357c9d2832f015503f607883b107860bec1f981d707420ffc21f8d25068a261c07e8c211422285450b83fd1236377c7298891225e062c23b8ea901e9050609f80f10a160504276855d06fa142c3f982b107de0dac3c283ad284105060ea851d0912191c8be9680827f04fc0fb81d101e20df43c283f307620eec13b84ef068e0fac22189492672283c73881dc827f0df428581f703a203c49c9878510ae064c2178ec105a60b7415e86270c3e0ef409f814117ca1fc414c817483ef0744133837d1dde0aac0fb850b01e20fcc1d883bb04ee07742f5426783a203c41be878510ae0fa4a0f841f06f20e140628627233e1f3c13383a2870b03c41c1c3f31a5615121bcc3ad01b6013a1afc73304a61c9213fc16703e2189c30f80e90779074613f835f0cfe07421afc27f07de0d7c3f788510eda2f3c0bc819307fe0fcc1e183ed077613bc22189490bb214645098a152bf23a44729868309550d7e0788eaa84ff0fbc3f9837c83a30fcc1e183ed04fe13ba0ced17d07c901be30f84df00de45f40e84193833a064c18ac627233e013a15ed19f0ed107568d0848883a3507c18a921f10ad01be8be806f033a107476b827c80df57347fa806f04f9069e35681d5034e188a0e5c47108e6072c0e841d583aa188a0f8c04f216614720eac54d0a8e187a0d3c3ad0a9903c6078837d07de124a078c37d09260fcc0788785087e0de407581a70cfe142c77786af109a042c69284011422283c6ef894d03aa13bc22287bf27d20b4421041d58556105c6d8814f0736501a0d3c0eb19e6597442b90fd08da13bc1af83e90776252472b8a11141e285450b81051bbe33dc4998e5311220e1c77f83cf08e611c40f881d5057a159c0d3437986fa1e141f980f105f6075c1bc867f1d290de6679885709de0fa48cc8d2912810dae6b7940686c30ef4311435f89be188219bc4fd011503c61c88395148203ac194944b03120cdc0788eef0c4e467c1f983bb09de0d8421e835f188652a4027436181ee0d7a078c42b01e10d7e1c88395066e0ca407583f31a4a283c49984ef06be03c4777885510ae0fbc3c2837c86bf0fa49188eff0d5a053c31384d906f208740614337883648da194c32907e504960058425024a215a0e8c1d1064d0cd6733856909ca3bbca7a40d98162036218ac7a7061b01d47778623033a215a04ac6ad012a0df403980712b9a2f3c20a81be812b0b9c64286ad00e20df420595cd179e124420a817509de025472b843309790b9e2128c7c850f1354818424d8cfe5612124c4e9091107b6207837b06ee0ea46b141dd880a1d920a5d42f011504961c8808d246e10041ce82fa80bb0e4c5e6404789b20cec399880f1046178c2cc8438805b103c1368c6d03fe24fc0b683e080331ebc1f680770f620e041d1400b801611bc023833b005a15fc00c803f0e961144099825103760df200cc14b00ba0eec02383c300321ebc1be87bf0746216427d81251421006600c837c824b33dc6ed81250c690066023802d001611bc126846f008e026c1e583c3029601741dd83b107fe00b42bf811908ca002c27d82490e7e09dc1388019135a280c5088ebb240a056e0f6885c803333dc6ed80190c69052e023802d0afe002c237814b008e002c14381dd0e7e056a0eec3c3102e01741dd80470f5e21645088cf71aba07720adc04708de00b4005833b101e45840ad4287808e00b4005846f04ee0df43698405049b0e8c11ec23d0ec507a60b8922683bb0e8c3df837c824b0e0c38a40df88de011c06f83cb021f026c1be40df80ba11bc02387d7076215fc08c84650d0a0eec2fa83ff01be33dc95081e9141e2854641894d28a2394c7b286b5073e1de486b40df94221a1477c812480bb0e44237800b0afe00b4023828706fa208c1d1809b07960f0c19d83b107fe043c124873f04ee1b4c75782710082017406580df1df2045c05992050ef6084c76240df805a0344237804701360f2c14383b10afe28445078ecf004a13bc9d28c8702de030c06280df0766113464540d189961d8a065c4550f7609349f2405d9eca27f462e8f831eca27f462e8ef9068a1b4c50188e312363b0c34d840902f23abc315811701a2017451e836b1852032c2ff405d920244e416284ef089e0c52020c6d31d5e0f2c1a283ff0d0a45540ee805d0812278c2318a0313fa1eec4718c5d0bfa17ec77c8055022e010410588ad12020a820eec6d304e23abc0ee8a0314221ad477c82f90c91077636982711d8607743bd82af84261ba20eec3450da6238c8aa80bf0172077448382650f760a84105824b116509c69a78bbb25dd077611a885903ba2842124c33b055e203a0eecddb0da61de44718f330491043e04d83cb0f5e35bc3e0827103ba043c27781ff092a0fa418681c705ce05b2186c3cb09da0b9e3428462855f026c1e5833b0762458415780710bbe0b9c27782710f5e3eb2173c33b03fe3eb46b787f71ad50abe8b093d30fee1d8a143c00b08de011c016857f0297) (ReplayFast.packedGroup 6 0x15740bb405b8d023be402d41d58bde1a044f741a1800a105479581a0838f001420a822902a6143c27c8075055650ec1f2848120a906860028bcd28765aec142419f8a16054a0c7c211216a161c78141819046001a0bbc2490a3a05b449f405b80b6216446781b682bf054c002850f09f22f3c03a82ab06dd054e002841510ae573408684e90ebe07fc94d4141800a04dc09a828c826f001424f808e813f001420a8fc70596573494d83e1013e0a1c0b140bd84061b9a05bc61f0282188a058c005084a4e0a049cad9031e365a043c105146900be2a98f84800b00bc04380b10dbe001400583ff07e60ecc1d886811a4a17bc1a28d95130e360c50780791bca07d44a6866523da12bc05a81ad026e230c084400586fa02c40178005010e0d5c685832907e60ecc21f84010d0234942f78a11141e28546ef894d1ca619942b7855324b21efc6b78445034a024a058c02f000a0df43c28087017a02c41f983b304ee1a044a485ef18b602dc50740bd87e60ecc13b83b11a4a1a042f78a0f1b0602de4a6840522fe1992058c02f010e0d5c1f983b3087e13bc34085ef1a4a106c5088a0f142a3b3c4a68e530cce15bc0a78ca1130611840d2860f01260314b5540939422377c7678a0f0bde0834307805b01622b12017c37d005e001404380b701260ec400583f309de0fac0a9873f1e76081487540a987a60cc405440938f0a267415f873d1ea20eb4aac965d200202f2017c277010e0ecc1f9800506fa1e1421f80930762002c1a280b709de0fac42e82911422283c50b829b123624cc44881dd1c363fe493d8eff005e3a6a05bc00506fa1e140bb837d000a1e1406d80b702be545c657415fa83e0f8c15580bd10ad02de3c280db283e36840af4093887e00141be8785016e13bc04983910652060427c83ad10ae0fa442e8427141d06063c292312cba143ca8e4093800a0df405b84ef04ee024c1d186d308da10fc04383b307e60ffc42e8c5b1422283c50a8a170be217cc6ef89331ca622446cb904f05024b6c125812b11a2240c0f5913d079a0a7a0bbc4f906f1057e0bb851d017b143c03a40b78f0a036c20d8cf307ca143c27c964e812700141be87850f7e09b492c80d10eca0eb4918965d0a1e14542868093058a0aa416882a508ba0dec49f80dd017a079c0e340af8d2625fa02dc5ef18c6253430780af23d9001604383ef06fa0fcc1d980050f16267442883b10cfe016c1e281d50bde0c5a02dc37d07de00143c58851188e06844ce808702ea09f4217400582be0e8c002808707660fb41ff827703021a042f78859188228445078a130ac202dc7618ecf1bb61ac44a68e9119a23364309866520c2016c0f9875102fa12a452f418187e60df41f78229033e0df41f7824e82ef13e42cd415f800a0fb41f9837d07de057c4ce876707621cac39683c30802176494e89e513ce394c44881f722ee13ba0afc18104ee1c14002808707660fb41f981770d02057a0bbc17706fa0fbc12783f3033f13bc221847e800b0df41f787af04ce00120c0c005087e21820bbc705000a09dc04383ed07e60df41f792f5045219fc42c815f90460ecc2f78a0f129a19948f68a111d9e2ffc50a8e5319ee284c1ff83bb041a05dc3ae86c9132a1b2c3058a2d22460c9c3d5815f120a238c22581808277208c1dd400584ee0fb43d887b7000a064c50883a30762021c1d983ed1046377c1dd85ed240e04ea0c9cd2507e500161be83ed0f620e8c3db87b50f5e09dc04383b307e60fbc97a82290cfe17bc6928a11141e28547678cf7129a394c5ff86650ade0f0c2a982fb0ec61dac5e78791033e066c00296452ab6208c1dd8329032509f616e86fc84cf1e2c4288c4703421d943b182d3182a01d2127c5b10a1e13e4a0f8f6e84534bd428784f924623dba0fbd08328390756a0e84850a1e32320e8c73304b5064e6ef846d11c614f436b86d50259063e0fa824e81570ecc1dd85ed015504ee2f683f307fe10fc15192df09e6360c082813a82ef17bc3444093979e024a078c2b302d102ae9b482fa810f03c41f9808701560df46a0817707dd062e49287af1266341a0bbc4ef08860ec41f5885d1422246c10c873f1e7608140058988810f02ac1be8d4107de1e2c07883b107e6021c1d18345096e100439f8f3b0df208a42728eef08bd05561a482c0810f02ac39387950ad637444b6801b01e2507c42b8eef02ee15a416b82d11046063c25a8ef31a86021a0a8c34704ca0b8448183f5017104ee36a813a81bf1dc46c440ab81be03c430081510c5602ac0058192815702ac0a8864301e20ec41f980df09de0fac221850b0c46031442e8a11123615120a8c0f107620fcc06f84ef07d6110c1a3827707fe02ac30083bb129241745088a0f05f6246c499842d03164ce40a881550daa0d320c5c65101e20ec41f984ef07d6142c31180c50a8904fe265828681bf02ac078827701be127c321941f06fa1fcc1f788230f0a0e8c18682ab01fa283c36986430762002c1a2818a81fb217421d82da81bf09dc07883b107e602ac1dd837d0fe6037c1f785f50f0a3a7c6c182fb080a19444eb93a504f9037e28587f307de1e1442b8379283d02ae055813f01e203f406f860101e218ac0c9c3f309de110c1d883eb1f3a0e0cb788a11141e285c4c38ddf02a2224405680d90b1a0d020a0d19f0a99))))) (q (q (q (ReplayFast.packedGroup 6 0x283c017953680131b5436b800906c625441018087132633dc4dc89ad031d00265088a151d8633dc72980870012063a042c3bb0bea0ffc1e185d91cda04b451a8c43062633dc0f7845702ca26b4869405b800a10541a2860711c61db450880fc807700ec36f83b307620d141ff8007000a0df404d806f07da0eec02d8681095a01e41e18e3704760e8a01dc27707660ec4003840107fe00141be809b00de0fb41dd81750bda08cc17d808503462f3c0f380190746091475a8cd10076115422b89c50a02136c08b40858bda0d1434084ad042a027405b899480c302144d0405b800e08c40ba4007800a043c1be80610766001c36f80a307760fb4002883d0f16024c1d1872d1cce3b8c02d89131b5e03dc17d80430786111c256815e8127001c00280a30f1601841d983bb00b6244c6d7940f01ee0bec1e187451dc6010c37c4061800e07d41be400786fa028c13b8061000e0e8c1dd83ed000a1ec40498095007a19440f283b1068a3a8c285819f034d025605183bb05f60404018850b033e05042778acb0761024e03083a304ee028c1dd83ed076617b4446815f08d5001e1d183bb07da00141e1800714d60eca030c37d00c21ce40028093013e0ed402680950ca207945e780752d4a078c391854e813f028c1dd800505f6040404f850b033e049472b84ee813f028c1dd803118861ebc21d844f013e13ba049c0610a4a028c382827707760ffc00283b30bda016c4898daf0c5e041417d803d0762002c1a280b702be13bc630844f18b6284450786d70daa080c6ef8933025623bc6cb88d101260bbc0f540b787fe0fb40028681016e238c62d89a1142213bc20a907a816f1eac1018665260a0d8a02dc3b307da264c67b8a1118c213bc02d815e80c30df41e1827701460eec1ff83ed000a018408c80b7012a042c638800b01be142c0cf88572b9a13bc3b6814d01d2318472b84cf0c4e2844083810509763b0c05e811681bf046405b810b07620d141f683c30bb2028c1dd800508ca17d473680f301be25dc4c989ab21a6051a06fc3ed01460eec1e185d9023202dc08583b1068a03cc2fa8e6d000a09dc36b86d501be13bc0968c43062610ec0d584bf05b503ce22a87b715620ba429740df98c2395c5088a13025a377c74880cd8f6e4a3a05bc3ed07861764051827707760ffc13083b3089a03342f684ad020a057c2778c6118b6284416c8ebd112a597a030c3c301460eec17d8101019a01841f68005026a0054245824c80c300141e180a307760bec08080cd04ee0ec400580b7159628d462184ef132610ec20a82cb00c1033605183bb07da0ecc256891302be33dc87384ee81470df4051809b00090086069834511ca20741b88c6f1192248434986970c2240641098243004203e409440b183fe126a051c0a301620df40518005019a208c09b8006819b09dc00280a3084a0ea41f6862b04c211941d98823074603340af84ef04ee0e8c3d88bcb019628445098a151d863af46ed8e911ca633646688f33043503363d880f30d0221645f7967681470df4037c0cd00de100431583b107da0ffc005834501460ecc0ba8231095a17bc34083c304760e8c3d8824510b237a42978a11141e1b6422b8ddf1bb625347cd871323da1d643a880b501c9028e0378175019a0014051878b07da105420880fd0cfe3bbc50a82ab1ca606746f68037078503361d8806f080209dc10883ed00160d1406683b310460e8c12286d3139e3342066c27708020ec41f681810c86208c1d187b1030d01be03783b307620fb4002800b10460e8c3d880cd0dbe1e2c06f823109de429c5088a131d9e246c74890c5023605e40a883c282f3001414084a70abd05461f687b107fe20f42ec90031b220b1c349833882370ecc0fb82fa81bf12b442c83c314221d1476786f91dc648ac26b82fb190e010a066c3ed07461ec41a283ff04ee1b4c079815f09de113c853852f1422284c1258ec31236238c748949b218a083c18c406f87620fb41ff8005081607d4051827700160d1441183a3000e1ec4369864300de142c4258eef057621646208a11141e284c2fd8ddb126638347488f33040a41840668151055613ba037c005093e31c4321827707da43fc3118857097601bc3b68ed309de26dc62e90a680c3253465e89b907da17641a283ff00c2205c2fe85fb01be05e42778c611596285472986cf0d92046c330836706d249d4164835482f30d141f68005082a1044ae6876d02f20a6c15781bc80c30d141f683ff197a25344bb806109de2b2c7e280f905b2080c2aa829a80c30d141f683ff000a119441e83c5082a1044ae6876d02f20a6c49d8203053247e4030840c85370d8c5088a131bbe3a4492081b71b210a6610180b3018e084c1b44291818a3472140c005076a155c42b84290922123a05bc50b02be001400380b704fb208c1de418183020012133c22d06e908c63c5800502a6157c27c8230849f142c00281f522ea31c427283ad101108ee3c5872b047649b479d87c909c2135c506851f0ed107de0698bdf20320fa40fb42498abe08b47ed4231898a13a429641f7a2ea081433f91a722ad07d63c58005128e0cd400340ddac8a037411880730ed2148426541a7834e31c4ae641f385ce0012085c005203e001c085813483cf2f3c002841104da13e426280748347001420a81a283bb) (ReplayFast.packedGroup 6 0x3aa419140b18f6e06dc0a18457070d028602a83ed240a0ffc9a78f6501660d8a043c01107760ec413b8055002a021c38280b109de042c04fc37d0fae04244fe8c5d10ba10ec04f86850bea0282085c7050fae09dc02a83ff0eda0df402487bf0d0a17d43b185530cca26844a6890b19ee283c50382f910b23d9405a89d51c2e1ef2058c1070761021e1d880550c020e8c36980b1010e0df408489fd18ba217421d809f0d0a17d45f1410990823cf433f80a2810f1b4c1be810913fa317442e843b010e027a084c0550ef21dec1e286d307fe3d9404488ff068a032c15081091422283c471843504162ab2084cceb1df203d2008c0111046033a083c2b700a902864a581110585004600a82770022208c1d14005800a0282032c00500c903f6002851a81f3001429140f3800a091a074c00514410396002817281bf001423340dd800a118a06dc0050a5503560028cce819f001421840c3800a0f6205ec00507ad015600283ca8083001435c401186fa001436987d707620f2c30080b1016e02f4a288f3d046a26ac5078a030f721eec42e8ec3005e1ba4373820b008200141e58f3d13fa252c1ff857b09823fbc00885fd035e015205ec0050fae0f2c3bc80bd140627f45038ddb18ba394c17a80419df2010400283cb0402287205ec00507961de43bd86850fae0ffc7b28845016a010405c80bd135627145078ceb05ea217418591d3022d02f64a986d3137202f47d38977099a0e3413240bd929a32f44dc853306b60d640939328816f027c00481ff09a60252058c0050da60ec41e583ff09de0d1c01283f7138a283c67582f52522040c04181171176241c05880b71086114c7848a0313fa44e4471893124e205f494f40b787ee0d1c3bd80b51eca1a6c4fe84371c9624c40be9690816300141e583b109de0fdc1ff80b1016a210c2298f091406031c1098ec3037902d63bd81c481630fdc1a3869b019e10da051c009013e131c027409f801240bc04ec5130f0e0de204dc00907c2260c0ff855d012b13a424340938aba121a043c5f51bd502161368a64807700ec405406f827e1efc25882c507264e94288851d01c6070c061405f889209ea02cc76d01fe1efc3b2876300961cc48b08d7d04b5012e3b28a91101a0bf419e40498eda017c07f403ba2c21d8a013c169127d0056005800504ee0f2c00a83ed0ede0ecc34a884113fa31745028e9114063b3c76183b107fe00bc1a28ef92386016c01380b3037a17cc025402f880e084c9084027822e06dc2d591e2802b002c002801507e6091c1be4021800a0edc1e54015800a0ecc01083c307961a541d8827707fe009c1d1933f002a18ac1a297050be617c402c802e804f0ecc010844d08ca0ec4411800507961a541dd803f0bda07a2010c3b3000a00ec1d1852508ca0f2c34a83b104ee0ffc3eb802708021d2c19d802105f6013422883b5026634bc25182512a2a0814a008cdd07be13ba010c2770da6034c010802f800a0f2c34a8345086e101c1fb805b04ee1b4c1ff967d019601bc044820b24ea092c47f81fb1239009e36986952cf60844b3e802700b60e9405c80b311ee26ac4e28a0f1132243c95490ed233a1b2c08b81cd0091009e40d8349069600bc013888a80770ec4042840100760bec411803f800a0f2c34a8db7077500ee01d803e810b001423283cb0d2a09dc108834500b6392c2038823000a0d141e5869507fe0eec2f6823302e249fc7f389ab141e056a02fc7bf0701016606980d50ef61de40598023117e25e412589251f360e1c0d8810880770cec1da8058805f0d2440d805f26ee1a7c06a802f007501be2f9820f004e022430a8c6b2c85016e204869f01aa10da017c4090d3e00bc307403b99b60bca017c98f1d9e2484501836d0dca211a00ac005077617b41d186d307960ffc68c801513262714507937b05ea03d41a2844111c2280c4db920526ee590c04440159372318c641897912ee48149bb834b004e0d74308400982ce3dc406d4007882602c2002c009005e07cc17d8009005e00141be8c85002a13bc6308a111bbe2904003812f089e1004236839d180204ea017c00500121094017837d22ea09240028009084a00bc1be91750cfe026c1f683b3000e10041ff84650bde12b41e1803b08da0afc277872b089e316c63083a30db61b645088a0f142a285c12287b11bbe33dc6ed894d1ca605749ab87131f8a199c05a81ad0ea20154072828f11ba0a745e9403b87660024017800506fa026c1f684ad078617bc21291750cfe1e2c4f78fdb130a26a447a8205000e1004002860b0c1e1b2c25d80c524da34741d183910756091417d812304e500be00483b306fa001404d802f09de001c01d812f18c22844767805b05e20eac33f82910c1d016e20082fb1046372c1dd403b800a026c00383ed0802205c2f683bb10460e8c3d8968b214d00be1be8009000e0014017822902a6071c425855f0a1e0eac8ff822101ba3472017c009000a0df421283b30d0217bc0ea8985181a00141d9868103da34740a783ab23da06844a6843b2011002601d8007000a00241be809b0f16093c03783bb0bea00bc0ba4009807618041d88345000e1004005800508ca09dc1be809b07da01bc0ba83bb033e17d4104805b005e1db436a86d707760ffc0428525001100be0cf8005082a215c07e867f1dde)) (q (ReplayFast.packedGroup 6 0x9e1d88055002600dc27180c522fa43fc33f843707d20f8c1e88496804718ac009802502ea0fb41d184010f62000436f80c307620ffc02a8345048a0824297843b08ae009c1d9869500b6400c12287b1006a28445078ddb190608fc6f7911d23ae1b64011807c806b1ec4675804d020600ec4ae8a031bb60a3a013c013006a0a2c1be802720861bec37c8a0d09ca3a1a013c64720ee0a4c013403587620d1400983ed07fe015401b84e322b2031433f843707d21024203813902c20f4476583e30eda0df41c9870105ae4a4a012c01307da0e8c3d880010dbe0ec402a804307763efc42c83c3141e0094277803507660df44a3876d241208d420981670a22043428e84e90ebe49e436240358d2a00d2021c0510766010c17d80550d2a004c1f683a3200601541d886950026034c1a28437080e016c1f683a30f62000436f83ff00f501f634a87b100f701bc3ba85d71d9501be3d88089016602e402689531422376c14481b88087015402883b30d2a004c1f683a30086400c1e1404380aa0ffc1d8801307da00041d1805107660d14021404d9df20132021c7b120a2149402d86950f621b7c641911d0076475c04480b912a6010c0268a111bb63ccc107897703721b64011404da38633ac08b4043809a1d141da826108ca01f477c845706862844509852f1bbe3a4411c83890fce0a5407b85cb043e010c2e0406b8d0a400a028c3b1068a004c1f683a3000215e413087b108ca21641f683c30bb20ffc02a8a11141e284c6ef8c831d2203347b2911d090605ec1a1403ba23a475c9bb80b2804f247c87e40138016004a00ec67f1a6100561958858802701541d8801d0d0a004c71d83f28027004c0008027002a0ecc00e83b107fe015400080130e4e0cec1be878300f5005600e80550d0a0ec400080130e0a1b7c0288015004d00761d8805500261c1400086df00760ecc34a801d00a30fcc6ab8a031412246c448805e804300841d9401d80760004009801d004f009c1be401d800200741be403b8762015400080130e4e00ec1f980a109de10fc1a286bf040a42f437f8051183d00ee000801300d60864013803b09dd01ae000801580360cec00a837c80c31efc025403b8036208c12c87a50a2209fa013c3d3141a42f200ec7bf0f060e0405490bc802b1c9c3df806a80270004009803b04320ec405883b306fa015434a83ff0dbe00545078a151906213c7298a55108a101c013401589de1e0c23280550d2a0e8c36f8ceb068a3be402d8061002a007400b40618bde216417c87af0ec6154c29f866500c2059200ac009002a104ca1182c5075a1f0c049401580de0054199855c8077004c01d80b187e6028e079837c80770ecc1d8800100760df419d80550d2a0ffc39f86df0f060d1403d80a30776005c03c801d90b210ec3d7801c80f71f5c03d8a11141e3b3c915859480f71a5442c807b0f5e025c4d540a38f0601bc1f494231c960de4102859d0e0501be00480151fea134c2ae81bb03fe1f0c188403b80aa1a541d880010e7e13bc66e82051a120df2013c7d70b7e1614364401d8012398c3b28763058a034415884e90826009a00ac009090e13a42b9401380020ec41d18013080200541f9824504b9005600083b10026086427783a3003a0eec1be8783002a39ec50883c319ee376c86d91bb01461ebc28882c4803b13bc1d1837d0802000401d83c308ca0ec41ff80550dbe1f5c05b8685068a00545088a0f142a00746ef8ddb19062534a288e5317fa3d9435a839f08ae11542df88170b0a0b942e240158f062164037885c802700541f980a109de0a3405e857906fa1cfc3c18f5f0ad6139400940a180aa00945078948802b0a340508579002a0df2050c10709dd021e288807480df363421d87af1abe0e4c1178fb508260f8201dc73d28e5004e39f8783007604f47718d6f02c6038c009406b8f0607f2028c1670a2207c2017c5110a2601d200ac33b0e7e1e0c7af80151dc615ac27281bb284604f40b1837f07c201442408296802b1e0c15a40119abe0c7a000c277000200441f9805507620fb46ad8bc88023000405e8055077e0fcc1d8827707fe005401783bb00220e8c0c98a0f190600944218d5709de0df43b6868500de018a008c6d31a4a28445078a171bb6320c448952900220c7408b844b0f7601ac9f2402f800202f4411802e80c71efc6368763007645840e8402f84ee00541d18055077e0fcc1d883ff0c0200bc5088a0f142e246c6ef8c83112248149a78f65018222f421f854513c20362017c7d707e601546758645005e38d45e38f09140628241098ddb11220bd407a890d064a10fc861402f87e601541ff87790ef61db43228ceb1be221641dc81cf022e1ebc0448011065a28242e5889108f10046902934f1eca02ca000c011076209dc00a808700aa0fb43b783bb08ca0ffc3008063140628144fe8a071d86246c6ef8cf7005e3a4462e8e5305f2329c1a283631df2000410885b90dd20da420488170406058406381468003329c77c810311e203d448683451c061dbc17581430fd20e2c2eb81610202041434d8001040604ac2fb906e80c701541f68e030ede11941ff8601240a4d3c7b280890166018c4768957014228445078a131d86377c67b8e91068a02c410890b504121ba478184a5102e1b5c267812d0c6102c648780b10fc6) (ReplayFast.packedGroup 6 0x59cb27404b8f0620140c48009009607742ae84870b26049a01dc0ff0e7e00ec03687a501da04ca0a5cd5f013a05640768f7081f703ec0ab40c7820e03bc034808f02a6144c0c0814b0c3613f42d18287018d058e046802c82a305dc0278caf075a054204ecd5f00ba4e940ff815901da004202dc17d00b5021e04e8009024e260c1f281dd0556021a078c10702c6116c078417388b20ac40b9415382a60562082c5130a2204cc08280748327053401783148323130c06b40018aca0002016c02d000101fe03f800080bb0174000414b829600020c7d47f000103f607e80008313342c000418785da00020c0c197000105f615c800082b30a14000400b801605620bdcbb1000105e6005850880d301a40004091812200020bad001000105ce94a8000826304c400040e781ce00020b5c8c7000105a62508000807300e40004165831200020b1c4f500010586246800082bf24ac000408b811600020adcd2300010236046800082ab476c00041538a72000201ec03d00010546a6e8000829f431c000414d882e00020a3c2ad00010516914800082875264000414180160c1209ec439000104e679b8000826f565c0004135ac760002099d55b000104bea228000825b51ec000412b9dea0002094c00b059d049e98b8000824b48dc0004123a632000208dcfbd0001044e78f8000822322c400040ed81da0002075c0eb0001043e5e68000821b002c1d3410b86ee000206bc00b01ad042620c8000820f103c0004105845a0002081c225000103fe115800081f7087400040ef87520002071c3af000103861d58000809702f40048805009617942ae8761090d036600080eb0ca248a431285110a26135403a955b044205bc20b40d3851a026e000840f013503469488190819b1f242748a5c80ef00040468076808f000403e805b01de03fc02387af046a023c2898196811f023c000404780020234023808e818f00042cc8597087102fe5278000806b0004058833b00fa1ccc04682b901fe023c00085e309be203c3d782350a2600d205bcddf26ad02c60008253133d012e3b1876500960eb427491b1292d02a61b98000804f0004a478026814f000402980190c8e4caca3d93eb0a9219fc289919f00ea019c6b78a5c814b0304881409380021cb42c140518002431c904402380020144a2280930142008c9b3871b01da038407d40a18002400403f80870c4d024e00086fb0ad6348c2468225011614444118ef506c101f600087270b0501ee000896d288a1c9c026807501da14441bb8623075609f203ccc7d000101de028808e80e700043df80731ee21e2407685110c4e4b4c70584b302260292039c00110461efc3b1876501a247541af80a501160954806811280bf0004028876501a25914aaa80ed01c2022a02dc0010f7e023411e4057a7d60002028c0730a2606fa026c87b0001010e64d8000807f000407583068077343c00040238002139426e86f5004500d62d183370c4d00ae000807500821234800851d0a6a15040534027800251141338074801f002c007402582d60002011c08b2aa9006600083ab0c8e2b5200bc0010a260eb42a68542802b002c50d80570051004e28991f4801f1a140ac400b86ae0006005801507e60ec402a800f0e0a10fc00094410dbe246c665805e801f004c00a805507fe0ec41f983bf07da0e8c06787b108de10fc015853710b6391c0628605184219fc1d982fb21fa004c1f687b100aa00541df83f307620eec7df88591aca0f0c5078a15142e009c6418e5311220bec0078bc6802b002c00b40038d1617bc382801510b21dd43bb8a11141e02fc06088e3129a025c46991ed0cca1cdc25781a500061b7200bc05500320ecc34a80010dbe004c1f683b107fe119402183bb068a00fc00b805b00f2115422b82df03f2387c20381608033008c00086df00260fb41d883ff00aa180400d83c30bb200ec20080430776006442c8c251422283c5098a150eea1ddc48d8ebd19ee320c7488e53229a3d943f38ded017220fc4a9815506ca09ac28240198076015400983ed0002008c00d83c300860df40ba85d901860ec41ff87af009a00941e083bd003237b40fc89a9039211ec652401980aa19fc3428019006a1e3c4c68ff4809b104ca118be52412139453c40439046008a01dc01307da0004011801b078617641d883ff00aa119441183bb068a00ec42c8a11141e28546ef8cf71906394c7b2911d0d9e174c88d8529020209a413c822280770ec400980010046208c02a83bb056e13bc00d872d07860fb43d78077072e3dd4a11802505f60ef408080351bda26b46ef8cf71e523e6a01ac07700aa19fc3428623224200640719208804b0ec40098055056e13bc1f685d907fe119408c80251bda07e44d589a9190631747b282de804b01dc02a867f0d0a006490481df0b51008e00983ed07620ffc02a83a30f6200942008023077621645088a0f1426377c6ed8c831d2208fc27f8f65223a05ec04480b9086a055411388e2804f19fc8ac4023802600940ba840107da0e8c3d880c30762015401182fb004e0ecc34a80d3068a09141e084370a5e0fa421d8499092e3c4c15340278046004c012817508020fb41d187b1018600041d883c1068a0914297843b004e0a2c1be8035028a3c4c73183e10b8641d201acc1905620c0c1f38f130939))) (q (q (ReplayFast.packedGroup 6 0x2417d8465004e0eec0538055004e0eec00a800f0e0a012404f4017811a031a00ac015080213bc00482fb073a009c4d883ba802b0154277800905f6003c00a83f3196a04ea00ac055001e03bc058803510460ef4023400980aa005c00a83f3001e02f401480090d0a39043b6837d00c61cc40304009801200a602a8017002a0fcc277844307e202f400780591879005e02a80e3002a003c07380bd002e049421f83e9187a1db4031837c802f015400a80e707e6003c27783f11f3a283c641828318b201ca00ac055026a13bc0078015002e1a146308a0f1906514442280670eda0fa43df81b50261005e02a8015026a13bc2278017187a0fa403c40279046003a00bc00f0eda0df43df805e802b003c02d837c802336cc17d400f801e0fcc00880a2801f003c008801700aa0ffc083846507661a2c2f783c503aa26144fe89a9015e295450d86cb030a04a2008c37d0746003c00a803b080200441f98027096e1ebc40c96ea80230df400780150076100409a82fb0f0639ec1e18045074609141ce80110f5e35bc42c80f1142228bc47c935c80231d8c02e916103fe538c08d8010801f015400b801509de01a41d9868b001e0fcc1be8c950312280c0298400801f0df400a801700d213bc007805507fe0ecc34586df0fae08d402b885901ba0b341e18a1507f616fc7299078801f0ffc02a83a30f761ee400a878300721004232801700d20ecc34585ef09de003c7678ddf0052182c25d8701040a11b41228c6126ae08dc08e820d0351015e02a83ff08ca0ecc345873d1ebe12ec02b918480d313bc00b801507460df43c18e7b078601a41f9844301060d441dd408386fa01a41f9801503121004277801700aa03f40474069802a1e0c73d801707461194034805507fe0eec2fa83c3013a3572034c4ef002a0064236806905f5012e09383e102ce5aec09c8074804f02f41844017851a005400b802700960df2013c37d00aa005c1f984ef08860fc400a83a30f060624200832908da1114122818b0a5d005e00b809b06f9005e1be805507fe13bc00b83b3002a00e420086df07461f5c2368245089e020c5e5852f141e0e74641893305f613448248a550b7e15dc0134083802a1e0c00b803908021ebc3b183ad07fe0154277844f08da0ecc23283a30d2a009c17d815d1bbe002a013c0e1004d005e00a8019002e0bea034c015007210041ce83a3048a11943eb844f1f9a14bc4948ddf06fa1ee43dd88fb14221e0c9488e7b01060f0c48a834e802f005c069837c802f015400a803908020e741d1824508ca1f5c277846d089e3f3429789251252377c1be87b90f76320c49988fb14221e0c82492911cf60bdc13a83c2802b01a400b8015074609dc1f987d700aa0ffc1dd85f5042e1a1468c825f014a112c3dd8df11c8e5bbc50a8403061641b2052c0550bea34643428217014a51444c989ab141e436c71582010d91029602a83ff0ef6163c04485631351005e00a83f30146005400b80690776002417d80879d3e0fca004c0eb01b2064c004837c80d3015404382fb002a0fcc03486851d8d021e00b801507e601a41be80f301d6063c09680a90b3a049c07c8e3d026501a600b801507e6028c043837c802f00541f9837d074603cc00b8068811f416c17d4069880213bc221885d1422014e6ef8444802f005c02a82fb07e613bc2218ccb1f55005e02a83ff09de0fcc25c844307e209dc3698165078609c405483bb10ba13ecb77918304be283c9de881b0ef602948a0401580aa0ffc00b846504ee0e8c1be8053078a041c03483b303aa26144fe8a55269e1dec00a406984ee1b4c03484012dd61ebc04740a79cba027667b800e811f027402a876d1ee21e24a2880ed141e36340ac4069820e01a40a58d6f08b6043c0d9811080a7005c02983b30bde11aa02bcecf001d014e27780170746014c200846d08d6023c2fa82fb077604b40c780570b3a03e2029c05507fe13bc13b80170d0a11941d1826108da11ac2278c610bfa17ec5088a0f1bbe320ca28934f223246ac05a8089125e047c1258fcd071e04340908236802f0ffc02a82770746005c02983b30d2a029c50782d519060eec04d8066814f0df40048dc3021d014e00b837d010e0a3200bc05507fe0e8c13b86d309de11b400b83b3016614940538401048a31845088a0f05aa376c4718c831bde1c442f880530f7243da059c05507fe0ecc34a844f04ee1b4c1e1844d267e3abc138970505fe032c3bd85f307f602cc05c811711763be45088a151d9e394c30a935301ad029e1d9803d014e0bea029c05504ee4d3c02940a780aa0ffc34a82770da6032cb3e8c611422283c50a8ddb11c6320c729805326a6083c8b980f480a701541ff827709a246ac044401788da13bc13b83a3002e1004122808f05f6014c1dd8c6108d628446ef8ddb26ae18b466a405380aa03ac07084ef0286191c05380530292280c07b80b6811f01541ff827701960914227839d02ba14bc4928ddf0f7226e46418a1113f24d3c88c92910c91005e1be80ef011e1e1c00b417d80f20514289812e82ef260c1f08caf0a39056e07687a502b5055e0e080be820b041c9049043029d0286082861d014104de07f81550f1a48240938167026e260c0a841538e4e06243c180bd00c102061d6878d01024c6c243855b02dd01b609383e107be) (ReplayFast.packedGroup 6 0x4dec17c88590c1e43b436580f50fb2060c46a81d8801700040028823027e03641dd82fb010e00040048005000e041c0b9802d01e2030c0748737127e078454a80cd09d2126c06a876b07ba013a002c00504ee00341dd8029076500160078055000a0f0c27782770ede005402a800f07fe09dc3b78007099e13bc20081db089e318461e8a1507d20fe4729807904460bea002c00f001201541ff800b09de09dc3b78007080211b422781db001a0eec002885d267230f4348868f141e1b5436b83f9011224cc17088ff22dd0036411800080170154277800b05f605f40a2801d07e5002e00088230776001c1318400800f000402a800b000e1cb40aa80ff13fe024c904800d026e04cc06280ed01920eca006c00100aa001c0498010800f0154006800b000e0ecc009801727360fca00bc05500164d244fe810703a9001e004800d001601940008823077609dc0b28006802713bc0068277001e0154103941a801b003c02a8277001a0f0c00b800100aa004c0058163087e00843d787370f964b240b6867f02a10086000800d0026208c1dd816307e6008474f82fa804303ac0c3819302120f6c5f24013801a004c0078055078609dc00bc4750765004e02a84ef0016004c00ad18307e5004e03b8000801b00340098001001603ec00a83b307e6005c00fc9fd140e31747298020802f01540058a54802b000409f808b02de00540a6802e80270154006801187e6002c8c184ee801b000402a88230776002c01e82fb0202003400b83b314b22952006c00110460eec01e82fb02020984277807708da0ecc2f6800d17963d2c508400d801e0eec1d985ed05f6040413b87b70f6a00446ef8cf711c64d5c055800d0fd50046007805507fe280c50880d08017003c02a80010eda1dbc0aa82768003004c013800f07fe0154008876d01fe1c0425d87750eee0e8c01283c300160ecc00083f3087e1ec442d8a11141e3b3c6ed8c83129a3ccc9bc80890172083c45d802b0d16007c0c886128057002400783ff00aa002c1d983a30f620094000843f10b628446ed8f330eee1dd41f98a0f19064de4044820f142e224476780110eda0df407f87012ab212ec3b195ab0b4a171c01582fb072a0c3c0e5402b804a002caac801101fe038c244800f07461ec4000867f0b3a048c06f4025804a009e00783a308020914000832907e610fc3d8819906a5009600880430eda004e007805500160ecc00083a3087e1ec434a92c880170df402a8009001e004400083f30746002c009840108460ca41908245004a0f0c145815f00e203b4099820504de1b446c740258012015400080130846004412b814709c605d40b5828c8027002c00880130786003c1d18001087e1ec42de885a80271d14271817a8017004c007800900020fcc200832106520e8c008843f0f62002c05d89db0905004e008876d01fe1c0425d804307860004048839505f6003c02a800107e6075c2ec87750eee0e8c21f87b110b6284450a8a171d7a394c44885311d4a36a489784690d3600ca008c009019d002e0078055007e0bec20083f310b2285450b8e531122004441f8a18800f0bec007805528363d5472e400180020e8c1e1800700aa01ac007400786fa003c1d180010786001c7df83ba800f003c00483a30016100412280cf00020a2c0b087b100260ecc0128173018615740ee833f010201040cd8195012a001a012c00f00aa0e8c00083c309de429c00cca151ca61a546f640138032057c17d8511073a00d40b981dc801701541ff800f0012033c08980ff004a0ecc1d184ef214e283c3d88a111bb63ccc641847d041e0154641869514aa1db427340018012003c02a83ff07461ec4067846500161a1411a88590eda1ddc3ba8a11141e285467b8ddb129a394c02184011aca08fc00983b3007e000417d83bb0bea30fc27f8cfd03a619948918a5e8027003c1ff87b10bde47b40bf8141078e0b841e486d92429002e02a83ff001e0e8c3d8846500260ecc34a837d004e0eec42c800b1aca388c50a8ecf19ee06343bb8e531b5e2f4a013c00f00aa004c1d9869507461ec47118055001e00240678013076614941d187b10eda1ddc3ba80430802091401382fb073a00d40b9855d03ba020401581950096131c243403589de11b4b0d40278012033c1d1811901c2009c0b981690aba0202013c055001e0ffc34a87b11c0613bc23690a71a8e0fec0378a110172377c45d9357015a035a009c00f00120e8c3d880cf007e0bec00983bb10b204045088ddf19ee18c440d856d080200941be40138012033c27180130c8600dc03f8a9d0b6d003e1f6800980720ffc02a800907661a54232800f006a1c9c3eb8027077617b4337800b26c6264c4d58ecf05f24dec46c86c9015e236c100403b80aa0ecc6928097141d00d601a803987e60024051402180aa0ecc34a8e13004100d602a83ff00120ecc34a846504ee00d417d8027077636bc67b800a806b0154007800907661a54232811901c2208c1dd85ed02e236740628029020e042a014c0550bda1a54277846d04823182004c37d0052003c0a980088053003c004801b0e4e056c4b6812f009a01d403e840100f604ac17d802707760ef408084c90c46310c27781952459005621f801502de05da00ac05507d230f2004c00905f6003c00a83f31d3e04ea00ac05507fe)) (q (ReplayFast.packedGroup 4 0x32bc3af8486801b00341d9800b07e600441e18055001e0064692401180020024042816d000a1cac93681610df6138426b80750206055c036400d80120014006878d2412049c288814e801b0004004800500160214636816d02a2144c050400b87fe01540048465020e00341dd800b0bea00441d9868b02f23b3c67b8daf05f60384401810a8023002c00683bb0012001409a82fb0202310c018843b0f5e041402e400b800201540068009020e0014016876d0f1a48243c7806d02ce04ac21d845b03fe3fd408a84e9017e329428b904713fa29541d94009801e015427780070802113c00483f319964ea2004c055001e13bc004868518c228445078a151d9e320c729800b1bda0f0a005c00100aa0014395801b10920eca004c055001e13bc00483c300160ecc34a903318c1002e000800500461e34904812f0a220142004c00100aa0014395801b10460ecc1dd809918c10016000800f0012015400283c304ee1dbc23a85d90766208c61287af01ca04f433f91ac800b002c0078055000a09dc3b7941b28a227f4507805500021a1441183bb0bea21744f78107087d002e02a800f001600441f983b304ee1dbc00f8a5480230004004800f00aa0ecc00282770ede11940b9802d01b61a5452a81dd140627f450383bb1d9e33dc62e8e530bda) (q (ReplayFast.packedGroup 2 0x15400083ff001e00241e280050dbe001c200800b07e60c84006843f065234945078a1719062534448928d063600441d9803b0d16475c3d7873723da030400181a511a64b5a008c00100aa003c00583f3001a349450a8e53000a006c1e186851bd900360058009000a00343c69209024e01b40b3898307ca) (ReplayFast.packedGroup 0 0x6fa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h44 h47 h48 h52 h53 h58 h59 h61 h63 h64 h91 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2901,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1494,Z2117⟩,⟨⟨(R u7 Z297 7),Z3324,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z985,Z3958,Z985,Z985⟩,Z1620,(R u48 Z2330 48)⟩,⟨⟨(R u27 Z484 27),Z3519,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3696,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1328 27),Z4128,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u6 Z1918 6),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3902,Z876,Z876⟩,Z1518,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3976,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u1 Z1644 1),Z2354⟩,⟨⟨Z533,Z3570,Z533,Z533⟩,⟨Z1181,Z4056,Z1181,Z1181⟩,Z1797,Z2639⟩,⟨⟨(R u70 Z679 70),Z3737,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1387,(R Z4155 u60 60),Z1387,Z1387⟩,(R u70 Z1951 70),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z903 27),Z3920,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1537,(R Z2218 u105 105)⟩,⟨⟨(R u65 Z405 65),Z3425,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z3996,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1699,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z569,Z3614,Z569,Z569⟩,⟨Z1213,Z4088,Z1213,Z1213⟩,Z1839,Z2687⟩,⟨⟨(R u71 Z729 71),Z3783,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1425 u91 91),(R u71 Z2000 71),Z2835⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3940,Z951,Z951⟩,(R (R Z1585 u91 91) u127 127),Z2281⟩,⟨⟨Z453,Z3481,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,Z2547⟩,⟨⟨Z610,Z3652,Z610,Z610⟩,⟨Z1281,(R Z4108 u53 53),Z1281,Z1281⟩,Z1883,Z2742⟩,⟨⟨(R Z787 u112 112),Z3829,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1477 u89 89) u125 125),Z2043,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2905,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3879,Z849,Z849⟩,Z1500,Z2135⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z991,Z3962,Z991,Z991⟩,Z1624,Z2334⟩,⟨⟨Z496,Z3540,Z496,Z496⟩,⟨(R u71 Z1152 71),Z4041,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,Z2607⟩,⟨⟨(R u6 Z650 6),Z3710,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4134,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u6 Z1924 6),Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3084 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3906,Z884,Z884⟩,Z1523,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z3982,Z1037,Z1037⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨(R Z551 u44 44),Z3577,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1189,(R Z4060 u60 60),Z1189,Z1189⟩,Z1803,Z2675⟩,⟨⟨(R u7 Z691 7),Z3758,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,(R Z4160 u53 53),Z1412,Z1412⟩,(R u7 Z1965 7),Z2803⟩⟩,⟨⟨⟨Z163,(R (R Z3184 u58 58) u64 64),Z163,Z163⟩,⟨Z911,Z3926,Z911,Z911⟩,(R u63 (R u27 Z1541 27) 63),Z2257⟩,⟨⟨Z425,Z3437,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4002,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z577,Z3619,Z577,Z577⟩,⟨(R u57 Z1225 57),Z4093,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,Z2691⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,Z1434,Z2005,Z2844⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3305,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z962,Z3944,Z962,Z962⟩,Z1590,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨Z460,Z3491,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4021,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z618,Z3658,Z618,Z618⟩,⟨(R Z1293 u58 58),Z4113,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,Z1481,(R Z2062 u112 112),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2909,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3883,Z860,Z860⟩,Z1509,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3968,Z999,Z999⟩,Z1629,Z2339⟩,⟨⟨Z513,Z3547,Z513,Z513⟩,⟨Z1158,(R Z4045 u60 60),Z1158,Z1158⟩,Z1778,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4138,Z1375,Z1375⟩,(R u70 Z1938 70),Z2787⟩⟩,⟨⟨⟨Z88,(R u123 Z3088 123),Z88,Z88⟩,⟨Z894,Z3912,Z894,Z894⟩,Z1529,(R (R (R Z2193 u44 44) u47 47) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z3988,Z1045,Z1045⟩,Z1661,(R Z2376 u112 112)⟩,⟨⟨Z555,Z3589,Z555,Z555⟩,⟨Z1196,Z4079,Z1196,Z1196⟩,(R (R Z1825 u44 44) u52 52),Z2679⟩,⟨⟨(R u7 Z703 7),Z3762,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,(R u7 Z1977 7),(R u63 Z2811 63)⟩⟩,⟨⟨⟨Z189,(R (R Z3205 u122 122) u125 125),Z189,Z189⟩,⟨Z925,(R Z3930 u53 53),Z925,Z925⟩,(R u63 Z1549 63),Z2264⟩,⟨⟨Z434,Z3445,Z434,Z434⟩,⟨(R u70 Z1089 70),(R Z4006 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1718,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z590,Z3633,Z590,Z590⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4098,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1851,Z2695⟩,⟨⟨Z751,Z3816,Z751,Z751⟩,(R Z1451 u61 61),(R u48 Z2019 48),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3314 u112 112) u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z3948,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1609 u64 64),Z2311⟩,⟨⟨Z469,Z3501,Z469,Z469⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2579⟩,⟨⟨(R Z627 u69 69),Z3665,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1309,(R Z4118 u53 53),Z1309,Z1309⟩,(R Z1901 u69 69),Z2765⟩,⟨⟨(R u1 Z804 1),Z3840,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,(R u57 Z2072 57),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3896,Z870,Z870⟩,Z1513,Z2156⟩,⟨⟨Z315,Z3353,Z315,Z315⟩,⟨Z1003,Z3972,Z1003,Z1003⟩,Z1636,(R u48 Z2343 48)⟩,⟨⟨Z527,Z3564,Z527,Z527⟩,⟨Z1172,Z4051,Z1172,Z1172⟩,Z1786,(R u123 Z2628 123)⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1380 27),(R Z4150 u60 60),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u70 Z1946 70),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3916,Z898,Z898⟩,Z1533,(R u123 Z2202 123)⟩,⟨⟨(R u1 Z386 1),Z3413,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z3992,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R Z2381 u112 112)⟩,⟨⟨Z565,Z3598,Z565,Z565⟩,⟨Z1204,Z4084,Z1204,Z1204⟩,Z1831,Z2683⟩,⟨⟨(R u71 Z721 71),Z3776,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,(R u71 Z1993 71),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z945 u91 91),(R Z3934 u60 60),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1562,(R Z2271 u112 112)⟩,⟨⟨Z443,Z3472,Z443,Z443⟩,⟨(R u70 Z1097 70),(R Z4010 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3642,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4103,Z1274,Z1274⟩,(R (R Z1876 u5 5) u53 53),Z2699⟩,⟨⟨Z760,Z3824,Z760,Z760⟩,Z1457,(R u48 Z2028 48),Z2862⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3954,Z978,Z978⟩,(R Z1613 u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u27 Z477 27),Z3510,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,Z3686,Z633,Z633⟩,⟨(R (R Z1319 u89 89) u122 122),Z4123,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2770⟩,⟨⟨(R u1 Z811 1),Z3866,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R u57 Z2080 57),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2902,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3876,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1496,Z2122⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z3959,Z988,Z988⟩,Z1621,(R u48 Z2331 48)⟩,⟨⟨Z487,Z3521,Z487,Z487⟩,⟨(R u71 Z1146 71),Z4037,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3703,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1330 27),(R Z4129 u60 60),(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u6 Z1920 6),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 (R u121 Z3039 121) 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3903,Z878,Z878⟩,Z1519,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z3979,Z1032,Z1032⟩,(R u1 Z1647 1),Z2360⟩,⟨⟨Z538,Z3572,Z538,Z538⟩,⟨Z1184,Z4057,Z1184,Z1184⟩,Z1798,(R u123 Z2640 123)⟩,⟨⟨Z682,Z3739,Z682,Z682⟩,⟨Z1389,Z4156,Z1389,Z1389⟩,Z1952,Z2800⟩⟩,⟨⟨⟨Z141,(R (R (R Z3180 u58 58) u61 61) u64 64),Z141,Z141⟩,⟨Z905,Z3921,Z905,Z905⟩,(R u63 Z1538 63),Z2251⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3427,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z574,Z3615,Z574,Z574⟩,⟨Z1214,Z4090,Z1214,Z1214⟩,Z1841,Z2688⟩,⟨⟨(R u71 Z730 71),Z3784,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u91 91),(R u71 Z2002 71),Z2836⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3941,Z952,Z952⟩,(R (R Z1586 u91 91) u127 127),Z2283⟩,⟨⟨Z454,Z3483,Z454,Z454⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,Z1733,Z2548⟩,⟨⟨Z612,Z3653,Z612,Z612⟩,⟨Z1283,Z4109,Z1283,Z1283⟩,Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z789 u112 112),Z3830,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1478 u125 125),Z2049,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2906,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3880,Z854,Z854⟩,Z1502,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z994,Z3965,Z994,Z994⟩,Z1626,Z2335⟩,⟨⟨Z501,Z3543,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4042,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,Z2610⟩,⟨⟨(R u6 Z651 6),Z3712,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4135 u53 53),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u6 Z1925 6),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3085 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3907,Z886,Z886⟩,Z1525,Z2170⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨Z1039,Z3983,Z1039,Z1039⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨(R Z552 u44 44),Z3578,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1190,Z4061,Z1190,Z1190⟩,(R (R Z1820 u44 44) u52 52),Z2676⟩,⟨⟨(R u7 Z694 7),Z3759,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,(R Z4162 u60 60),Z1413,Z1413⟩,(R u7 Z1968 7),Z2804⟩⟩,⟨⟨⟨Z164,Z3198,Z164,Z164⟩,⟨(R u27 Z913 27),Z3927,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 Z1543 63),Z2258⟩,⟨⟨Z427,Z3439,Z427,Z427⟩,⟨(R u6 Z1076 6),Z4003,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z578,Z3620,Z578,Z578⟩,⟨(R u57 Z1226 57),Z4095,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,Z2692⟩,⟨⟨Z745,Z3791,Z745,Z745⟩,Z1440,Z2011,Z2845⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3308,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z3945,Z963,Z963⟩,Z1595,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z463,Z3495,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4022,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1743,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z619,Z3660,Z619,Z619⟩,⟨(R Z1294 u58 58),Z4114,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R Z2063 u112 112),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2910,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3884,Z863,Z863⟩,Z1510,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,(R Z3969 u53 53),Z1000,Z1000⟩,Z1633,(R u48 Z2340 48)⟩,⟨⟨(R Z521 u91 91),Z3548,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,Z4046,Z1163,Z1163⟩,Z1780,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1376 27),Z4147,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u70 Z1940 70),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3913,Z895,Z895⟩,Z1530,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u1 Z377 1),Z3403,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z3989,Z1048,Z1048⟩,(R u65 Z1670 65),(R Z2377 u112 112)⟩,⟨⟨Z557,Z3591,Z557,Z557⟩,⟨Z1198,Z4080,Z1198,Z1198⟩,Z1826,Z2680⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R Z1979 u47 47),Z2813⟩⟩,⟨⟨⟨Z190,(R (R Z3206 u122 122) u125 125),Z190,Z190⟩,⟨Z928,Z3931,Z928,Z928⟩,(R u63 Z1550 63),Z2265⟩,⟨⟨Z437,Z3446,Z437,Z437⟩,⟨(R u70 Z1091 70),Z4007,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,(R u57 Z2490 57)⟩,⟨⟨Z596,Z3635,Z596,Z596⟩,⟨(R u57 Z1234 57),(R Z4099 u60 60),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2696⟩,⟨⟨(R u48 Z752 48),Z3817,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1453 u61 61),(R u48 Z2022 48),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3315 u112 112) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z3951,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1610 u64 64),Z2317⟩,⟨⟨Z472,Z3505,Z472,Z472⟩,⟨(R u7 Z1126 7),(R Z4027 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1748,Z2580⟩,⟨⟨(R Z628 u69 69),Z3666,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,(R Z1902 u69 69),Z2766⟩,⟨⟨(R u1 Z806 1),Z3841,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R u57 Z2074 57),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3897,Z872,Z872⟩,Z1514,Z2158⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,(R Z3973 u60 60),Z1004,Z1004⟩,Z1637,(R u48 Z2345 48)⟩,⟨⟨Z528,Z3566,Z528,Z528⟩,⟨Z1174,Z4052,Z1174,Z1174⟩,Z1794,(R u123 Z2629 123)⟩,⟨⟨(R u70 Z674 70),Z3724,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1381 27),Z4151,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u70 Z1947 70),Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z3917,Z899,Z899⟩,Z1534,Z2214⟩,⟨⟨Z391,Z3415,Z391,Z391⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,Z1693,Z2419⟩,⟨⟨Z566,Z3599,Z566,Z566⟩,⟨Z1207,(R Z4085 u53 53),Z1207,Z1207⟩,Z1836,Z2684⟩,⟨⟨(R u71 Z723 71),Z3778,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u71 Z1994 71),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z948 u91 91),Z3935,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1563,(R Z2274 u112 112)⟩,⟨⟨Z448,Z3475,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4011,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨(R Z604 u5 5),Z3644,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1275,Z4104,Z1275,Z1275⟩,Z1879,Z2729⟩,⟨⟨Z768,Z3826,Z768,Z768⟩,Z1462,Z2034,Z2863⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z3955,Z979,Z979⟩,Z1614,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z478,Z3512,Z478,Z478⟩,⟨Z1132,Z4032,Z1132,Z1132⟩,Z1754,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4125,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2771⟩,⟨⟨Z814,Z3868,Z814,Z814⟩,Z1491,(R u57 Z2081 57),Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2903,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3877,Z845,Z845⟩,Z1497,Z2124⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z3960,Z989,Z989⟩,Z1622,(R u48 Z2332 48)⟩,⟨⟨(R u27 Z490 27),Z3522,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1148 71),Z4038,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1769,Z2594⟩,⟨⟨(R u6 Z647 6),Z3707,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1336 27),Z4130,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u6 Z1921 6),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u123 (R Z3050 u91 91) 123) u127 127),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3904,Z880,Z880⟩,Z1520,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z3980,Z1034,Z1034⟩,(R u1 Z1649 1),Z2361⟩,⟨⟨Z541,Z3574,Z541,Z541⟩,⟨Z1186,(R Z4058 u53 53),Z1186,Z1186⟩,Z1799,(R Z2643 u113 113)⟩,⟨⟨Z686,Z3749,Z686,Z686⟩,⟨Z1392,(R Z4158 u53 53),Z1392,Z1392⟩,Z1958,Z2801⟩⟩,⟨⟨⟨Z161,(R (R (R Z3181 u58 58) u61 61) u64 64),Z161,Z161⟩,⟨(R u27 Z907 27),Z3922,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1539 27),Z2252⟩,⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R u6 Z1071 6),Z3998,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z575,Z3616,Z575,Z575⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4091,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1843,Z2689⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R u71 Z2003 71),Z2838⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3301,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z3942,Z953,Z953⟩,Z1587,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨Z457,Z3486,Z457,Z457⟩,⟨Z1110,Z4019,Z1110,Z1110⟩,Z1736,Z2560⟩,⟨⟨Z613,Z3654,Z613,Z613⟩,⟨(R Z1291 u58 58),(R Z4110 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z790 u112 112),Z3831,(R Z790 u112 112),(R Z790 u112 112)⟩,(R (R Z1479 u89 89) u125 125),(R Z2059 u112 112),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2907,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3881,Z856,Z856⟩,Z1505,(R Z2139 u44 44)⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z3966,Z995,Z995⟩,Z1627,Z2336⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,⟨(R u71 Z1155 71),(R Z4043 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3713,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4136,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z1926,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3086 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3908,Z889,Z889⟩,Z1526,Z2185⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z3984,Z1041,Z1041⟩,(R u1 Z1656 1),Z2372⟩,⟨⟨(R Z553 u44 44),Z3579,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1191,Z4077,Z1191,Z1191⟩,(R (R Z1823 u44 44) u52 52),Z2677⟩,⟨⟨(R u7 Z697 7),Z3760,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,Z4163,Z1414,Z1414⟩,(R u7 Z1971 7),Z2805⟩⟩,⟨⟨⟨Z187,Z3200,Z187,Z187⟩,⟨(R u27 Z916 27),Z3928,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 Z1544 63),Z2259⟩,⟨⟨Z431,Z3441,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4004,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩,⟨⟨Z579,Z3623,Z579,Z579⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4096,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1849,Z2693⟩,⟨⟨(R u48 Z746 48),Z3792,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1449,(R u48 Z2016 48),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3311 u112 112) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3946,Z972,Z972⟩,Z1599,Z2304⟩,⟨⟨Z466,Z3498,Z466,Z466⟩,⟨(R u7 Z1120 7),Z4023,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,(R Z2566 u58 58)⟩,⟨⟨Z622,Z3661,Z622,Z622⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1895,Z2753⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,(R u57 Z2067 57),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2911,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3885,Z866,Z866⟩,Z1511,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,(R Z3970 u53 53),Z1001,Z1001⟩,Z1634,(R u48 Z2341 48)⟩,⟨⟨(R Z525 u91 91),Z3550,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1168,Z4049,Z1168,Z1168⟩,Z1783,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1377 27),(R Z4148 u53 53),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u70 Z1941 70),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3914,Z896,Z896⟩,Z1531,(R (R (R Z2195 u44 44) u47 47) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3405,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z3990,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨Z560,Z3593,Z560,Z560⟩,⟨Z1200,Z4081,Z1200,Z1200⟩,Z1828,Z2681⟩,⟨⟨(R u71 Z717 71),Z3773,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u71 Z1988 71),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3207 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3932,Z931,Z931⟩,(R u63 (R u27 Z1552 27) 63),Z2269⟩,⟨⟨Z440,Z3469,Z440,Z440⟩,⟨(R u70 Z1093 70),Z4008,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,(R u57 Z2496 57)⟩,⟨⟨Z599,Z3639,Z599,Z599⟩,⟨(R u57 Z1235 57),Z4100,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1853,Z2697⟩,⟨⟨(R u48 Z755 48),Z3820,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1454 u61 61),Z2023,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),Z3952,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1611 u64 64),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z473,Z3508,Z473,Z473⟩,⟨(R u7 Z1127 7),Z4028,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2583⟩,⟨⟨(R Z630 u69 69),Z3670,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4120 u60 60),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1903 u69 69),Z2767⟩,⟨⟨(R u1 Z808 1),Z3854,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,(R u57 Z2076 57),Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3900,Z873,Z873⟩,Z1516,Z2161⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1006,(R Z3974 u60 60),Z1006,Z1006⟩,Z1638,Z2346⟩,⟨⟨Z529,Z3568,Z529,Z529⟩,⟨Z1176,Z4053,Z1176,Z1176⟩,Z1795,(R u123 Z2637 123)⟩,⟨⟨(R u70 Z676 70),Z3733,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1383 27),(R Z4153 u53 53),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u70 Z1949 70),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z900 27),Z3918,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1535 27),(R u123 Z2215 123)⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z3994,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1695,Z2421⟩,⟨⟨Z567,Z3602,Z567,Z567⟩,⟨Z1210,Z4086,Z1210,Z1210⟩,Z1837,Z2685⟩,⟨⟨(R u71 Z726 71),Z3780,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u91 91),(R u71 Z1997 71),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u91 91),Z3936,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1582 u91 91) u127 127),(R Z2275 u112 112)⟩,⟨⟨Z450,Z3477,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4012,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R Z2511 u53 53)⟩,⟨⟨Z607,Z3645,Z607,Z607⟩,⟨Z1277,Z4106,Z1277,Z1277⟩,Z1880,Z2730⟩,⟨⟨Z771,Z3827,Z771,Z771⟩,Z1468,Z2038,Z2869⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z3956,Z980,Z980⟩,Z1617,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u27 Z480 27),Z3515,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1757,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4126,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1914 6),(R Z2776 u53 53)⟩,⟨⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R u57 Z2083 57),Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2904,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3878,Z847,Z847⟩,Z1499,Z2126⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z3961,Z990,Z990⟩,Z1623,(R u48 Z2333 48)⟩,⟨⟨(R u27 Z493 27),Z3524,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1150 71),Z4039,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1772,Z2606⟩,⟨⟨(R u6 Z648 6),Z3708,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4133,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u6 Z1923 6),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3083 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3905,Z882,Z882⟩,Z1522,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z3981,Z1035,Z1035⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨(R Z550 u44 44),Z3575,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1187,Z4059,Z1187,Z1187⟩,Z1800,Z2674⟩,⟨⟨(R u7 Z688 7),Z3756,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1401 u60 60),(R (R Z4159 u53 53) u60 60),(R Z1401 u60 60),(R Z1401 u60 60)⟩,(R u7 Z1962 7),Z2802⟩⟩,⟨⟨⟨Z162,(R (R Z3183 u58 58) u61 61),Z162,Z162⟩,⟨(R u27 Z909 27),Z3925,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u27 Z1540 27),Z2253⟩,⟨⟨Z424,Z3434,Z424,Z424⟩,⟨(R u6 Z1073 6),Z4001,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,(R u48 Z2450 48)⟩,⟨⟨Z576,Z3617,Z576,Z576⟩,⟨(R u57 Z1223 57),Z4092,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1846,Z2690⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,Z1431,(R u71 Z2004 71),Z2839⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3303,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3943,Z957,Z957⟩,Z1589,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z459,Z3488,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4020,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z616,Z3656,Z616,Z616⟩,⟨(R Z1292 u58 58),Z4111,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1889,(R Z2750 u125 125)⟩,⟨⟨(R Z791 u112 112),Z3832,(R Z791 u112 112),(R Z791 u112 112)⟩,(R (R Z1480 u89 89) u125 125),(R Z2061 u112 112),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2908,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3882,Z858,Z858⟩,Z1508,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3967,Z998,Z998⟩,Z1628,Z2337⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,⟨(R u71 Z1156 71),Z4044,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3715,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4137 u60 60),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1935 70),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3087 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3911,Z892,Z892⟩,Z1528,(R (R (R Z2191 u44 44) u47 47) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z3987,Z1043,Z1043⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z554,Z3582,Z554,Z554⟩,⟨Z1194,Z4078,Z1194,Z1194⟩,(R (R Z1824 u44 44) u52 52),Z2678⟩,⟨⟨(R u7 Z700 7),Z3761,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,(R Z4165 u60 60),Z1415,Z1415⟩,(R u7 Z1974 7),Z2806⟩⟩,⟨⟨⟨Z188,Z3204,Z188,Z188⟩,⟨Z921,(R Z3929 u53 53),Z921,Z921⟩,(R u63 (R u27 Z1547 27) 63),Z2263⟩,⟨⟨Z433,Z3443,Z433,Z433⟩,⟨(R u70 Z1086 70),(R Z4005 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1716,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4097 u53 53),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1850,Z2694⟩,⟨⟨(R u48 Z749 48),Z3810,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1450 u61 61),Z2017,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3313 u112 112) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z3947,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1601,Z2306⟩,⟨⟨Z468,Z3500,Z468,Z468⟩,⟨(R u7 Z1122 7),Z4025,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z625,Z3663,Z625,Z625⟩,⟨Z1307,Z4117,Z1307,Z1307⟩,(R Z1900 u69 69),Z2764⟩,⟨⟨(R u1 Z802 1),Z3839,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1484,(R u57 Z2070 57),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3886,Z868,Z868⟩,Z1512,Z2154⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3971,Z1002,Z1002⟩,Z1635,(R u48 Z2342 48)⟩,⟨⟨(R Z526 u91 91),Z3563,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1170,Z4050,Z1170,Z1170⟩,Z1784,(R u123 Z2625 123)⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1378 27),Z4149,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u70 Z1944 70),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3097,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3915,Z897,Z897⟩,Z1532,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨(R u1 Z385 1),Z3412,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z3991,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),(R Z2379 u112 112)⟩,⟨⟨Z561,Z3596,Z561,Z561⟩,⟨Z1202,Z4083,Z1202,Z1202⟩,Z1830,Z2682⟩,⟨⟨(R u71 Z720 71),Z3775,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R u71 Z1991 71),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3209 u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,(R Z3933 u60 60),Z937,Z937⟩,(R u63 (R u27 Z1553 27) 63),(R Z2270 u112 112)⟩,⟨⟨Z442,Z3470,Z442,Z442⟩,⟨(R u70 Z1095 70),(R Z4009 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3641,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,(R (R Z1875 u5 5) u53 53),Z2698⟩,⟨⟨(R u48 Z758 48),Z3823,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1456,(R u48 Z2025 48),Z2859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z3953,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1612 u64 64),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z474,Z3509,Z474,Z474⟩,⟨(R u7 Z1129 7),(R Z4029 u60 60),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,Z2586⟩,⟨⟨(R Z631 u69 69),Z3672,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4121,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1905,Z2768⟩,⟨⟨(R u1 Z809 1),Z3861,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1488,(R u57 Z2078 57),Z2893⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 (R u121 Z3027 121) 123),Z35,Z35⟩,⟨Z875,Z3901,Z875,Z875⟩,Z1517,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3975,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1639,Z2348⟩,⟨⟨Z532,Z3569,Z532,Z532⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,Z1796,(R u123 Z2638 123)⟩,⟨⟨(R u70 Z677 70),Z3735,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1386,Z4154,Z1386,Z1386⟩,(R u70 Z1950 70),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z3919,Z902,Z902⟩,Z1536,(R u123 Z2216 123)⟩,⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z3995,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z568,Z3613,Z568,Z568⟩,⟨Z1212,(R Z4087 u60 60),Z1212,Z1212⟩,Z1838,Z2686⟩,⟨⟨(R u71 Z727 71),Z3782,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1423 u91 91),(R u71 Z1999 71),Z2833⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z3939,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1583 u91 91) u127 127),Z2276⟩,⟨⟨Z451,Z3479,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,Z2541⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,⟨Z1280,Z4107,Z1280,Z1280⟩,Z1881,Z2736⟩,⟨⟨Z777,Z3828,Z777,Z777⟩,(R (R Z1476 u89 89) u125 125),Z2040,Z2875⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3323,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z981,Z3957,Z981,Z981⟩,Z1618,Z2329⟩,⟨⟨Z481,Z3517,Z481,Z481⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3692,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1325 27),(R Z4127 u53 53),(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u6 Z1915 6),(R Z2777 u53 53)⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2086,Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
