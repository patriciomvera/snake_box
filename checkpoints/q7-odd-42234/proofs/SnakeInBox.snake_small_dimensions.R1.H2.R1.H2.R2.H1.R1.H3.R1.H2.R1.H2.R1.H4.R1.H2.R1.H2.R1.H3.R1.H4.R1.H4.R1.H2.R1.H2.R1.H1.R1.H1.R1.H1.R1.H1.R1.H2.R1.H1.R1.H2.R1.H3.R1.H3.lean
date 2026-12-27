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
private def s2466332 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 129204361715875) (lf 8486430125394151096454) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 16644882534) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 1080978823225868432) (lf 3227913)) (node (lf 155033018785810) (lf 11584825526706189451290) (lf 6913024035) (lf 3408193)) (node (lf 55528894275619) (lf 105015844126878) (lf 1941613) (lf 3441021))) (node (node (node (lf 172037) (lf 105565196386356) (lf 172037) (lf 172037)) (lf 11611234469) (lf 8560226109437932765320) (lf 16712016089)) (node (lf 29139004497941) (lf 31339638464533) (lf 120960776315076) (lf 3211543)) (node (lf 6241361947) (lf 33539064504365) (lf 127558718357668) (lf 3490121)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 130307900350669) (lf 12483338298))) (node (node (node (lf 79790579942186610048679940) (lf 16644522042) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4228243499) (lf 1679437) (lf 140754468831452)) (node (lf 7822122132367603810436) (lf 1396149973103820822) (lf 1117012018828214424) (lf 3162407)) (node (lf 8117414157133615939732) (lf 106115557187741) (lf 136904835916005) (lf 3375461)) (node (lf 127005338443943) (lf 55530505150531) (lf 7584211047) (lf 10201653272))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 14027448523) (lf 3195139)) (node (lf 10330428900450345582600) (lf 136902151184565) (lf 139103053766869) (lf 3473717)) (node (lf 864779649745649808) (lf 9298010295745849426076) (lf 136905372803241) (lf 3457393)) (node (lf 128105521225897) (lf 125908377215173) (lf 62129722499121) (lf 2031751)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704719384) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 1646665) (lf 9445818463007429755056)) (node (node (lf 5570207763) (lf 16913350780) (lf 5570207763) (lf 5570207763)) (lf 8855234388183685070992) (lf 1744981) (lf 3260685)) (node (lf 120407060603027) (lf 103916399583387) (lf 59930162274341) (lf 3547567)) (node (lf 55528894341157) (lf 11806208975238779568160) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 1220741) (lf 126455917625396) (lf 1220741) (lf 1220741)) (lf 12685025453) (lf 22146547787) (lf 141303956185273)) (node (lf 83418980732527781374738436) (lf 11363446580124630417428) (lf 990910679573102740) (lf 3490073)) (node (lf 6241361941) (lf 68723570860061) (lf 61029808365607) (lf 3391829)) (node (lf 8412526040113556504708) (lf 9445602264933327044768) (lf 139104396091621) (lf 1753221))) (node (node (node (lf 6198790635083801870468) (lf 126456722931776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 7315628109) (lf 909375)) (node (lf 1677910035) (lf 4362543157) (lf 120960977551514) (lf 3457321)) (node (lf 10671579287) (lf 139100906021045) (lf 132506789404873) (lf 3506533)) (node (lf 1035923583015338118) (lf 55531042086981) (lf 132507192090855) (lf 12886007872))) (node (node (node (lf 1433759) (lf 1917142) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 16040714443) (lf 3285391)) (node (lf 119307817394327) (lf 106115288604825) (lf 139103053717709) (lf 3408183)) (node (lf 2885984291) (lf 4362592315) (lf 9150666052579048063144) (lf 3359091)) (node (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 1657386792527724592) (lf 12885426193)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 3020251173) (lf 114912455614661) (lf 203416228479026)) (node (lf 10134659219) (lf 3557187619) (lf 1531274456545771540) (lf 3211535)) (node (lf 120409073901723) (lf 855787295844155546) (lf 13134568224772871192612) (lf 3342661)) (node (lf 99517145063587) (lf 106115691421881) (lf 13429734148748914294828) (lf 3473791))) (node (node (node (lf 188423) (lf 138550545711156) (lf 188423) (lf 188423)) (lf 15906349229) (lf 129206375243971) (lf 2072701)) (node (lf 99516339626131) (lf 103915996881045) (lf 136903762043093) (lf 3277083)) (node (lf 12684861595) (lf 68723839311917) (lf 1612349146650951718) (lf 3539285)) (node (lf 3154452519) (lf 97322144410151951708749891) (lf 139104396091565) (lf 15436128358))) (node (node (node (lf 630813) (lf 138551351017536) (lf 630813) (lf 630813)) (lf 16040468655) (lf 15906480331) (lf 141304224686273)) (node (lf 118208171548823) (lf 4362543129) (lf 6241820749) (lf 3260715)) (node (lf 35736342732825) (lf 106115557138589) (lf 128108608430249) (lf 3424615)) (node (lf 10920724715757726105608) (lf 112713432342723) (lf 132507192058031) (lf 15301640199))) (node (node (node (lf 139273) (lf 16107913328) (lf 139273) (lf 139273)) (lf 91882494582086001678942224) (lf 7583965261) (lf 3416479)) (node (lf 101715094446217) (lf 1116998273120764072) (lf 761937) (lf 3391803)) (node (lf 6644129827) (lf 516155) (lf 9150666052578913616040) (lf 3539315)) (node (lf 1342097980676988962) (lf 1468213065706651654) (lf 141303419363537) (lf 15301640209)))) (node (node (node (node (lf 1597587) (lf 15704850472) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 128107668906181) (lf 16644882646)) (node (lf 1220629) (lf 417811) (lf 121510599237829) (lf 3326223)) (node (lf 1286173) (lf 35738222026805) (lf 128108474179749) (lf 3342663)) (node (lf 125906229436579) (lf 106115557105825) (lf 139104396091627) (lf 1089553))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 129207314800843) (lf 208915598639164)) (node (lf 117108525703317) (lf 103366241058964) (lf 119311307448473) (lf 3457315)) (node (lf 14832378013) (lf 95507501207548606221221916) (lf 131407143297191) (lf 3473761)) (node (lf 6912598055) (lf 111063963566275) (lf 9298240007368016167084) (lf 2031621))) (node (node (node (lf 1679517) (lf 14363033684) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 14832738501) (lf 141304157569216)) (node (lf 963857191810515078) (lf 31339638497305) (lf 8389369885) (lf 3309873)) (node (lf 10625612834976674545680) (lf 139100905971885) (lf 136904835899593) (lf 3285391)) (node (lf 101716168335525) (lf 125907840311491) (lf 1080995317913796782) (lf 1917063))) (node (node (node (lf 1187977) (lf 131956697071716) (lf 1187977) (lf 1187977)) (lf 106114751783085) (lf 132505178595529) (lf 3547567)) (node (lf 7969822186296669536392) (lf 1531963) (lf 6913040483) (lf 3178813)) (node (lf 11476983971) (lf 106115691405471) (lf 130857723322538) (lf 3219847)) (node (lf 102815948431523) (lf 127007083520195) (lf 141303419314353) (lf 16107044881))))) (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 8486466154191170060422) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 5704933443) (lf 3178765)) (node (lf 102815008792731) (lf 11584834533905444192282) (lf 13060754226330580041762) (lf 3440961)) (node (lf 29140078370853) (lf 1581121) (lf 68727060930661) (lf 3473789))) (node (node (node (lf 303109) (lf 109963242962996) (lf 303109) (lf 303109)) (lf 12684992683) (lf 8560262138234951729288) (lf 16712016057)) (node (lf 46732801155093) (lf 33538661720085) (lf 120960776315028) (lf 3227927)) (node (lf 2214830101) (lf 33539064504349) (lf 129757741613220) (lf 3162443)) (node (lf 6641602578041397330052) (lf 9445602264933595545776) (lf 130307900350637) (lf 12885991488))) (node (node (node (lf 79791760533807327459983364) (lf 138550948364346) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449468971) (lf 7315529805) (lf 140754468831420)) (node (lf 7822230220957683957892) (lf 1396146674166186006) (lf 121510733373595) (lf 3375401)) (node (lf 10805829787) (lf 139101174472891) (lf 128108608659657) (lf 3391845)) (node (lf 127005338427555) (lf 55531042021443) (lf 62129856897071) (lf 11275395112))) (node (node (node (lf 1302663) (lf 1786070) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 14027448519) (lf 3219847)) (node (lf 88520954929301) (lf 101716973658265) (lf 121510733455517) (lf 3506485)) (node (lf 864779649611399312) (lf 9298023808193998979228) (lf 132506789159081) (lf 3482023)) (node (lf 6789194545579406164104) (lf 125908377247941) (lf 1657386792662171728) (lf 16912449543)))) (node (node (node (node (lf 1204357) (lf 16644243480) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 1477224663142154308) (lf 811091)) (node (node (lf 1812127763) (lf 16644964464) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320592) (lf 51132995624981) (lf 3293453)) (node (lf 120409073885339) (lf 105015911211163) (lf 1603340847750594628) (lf 3359043)) (node (lf 88253503491431971867082756) (lf 11806208975238779502624) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 1351813) (lf 15704948788) (lf 1351813) (lf 1351813)) (lf 15906250925) (lf 113813212455107) (lf 141303956054201)) (node (lf 86321931657363) (lf 11363464594523139899412) (lf 14430036119) (lf 3162395)) (node (lf 6241624093) (lf 35738221977645) (lf 1612349146651181126) (lf 3424597)) (node (lf 1368103) (lf 9445602263833815416992) (lf 132507057823949) (lf 15301640197))) (node (node (node (lf 7379382255801213173892) (lf 15705047104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 14027432139) (lf 25636487230)) (node (lf 1252013892092182534) (lf 3825639465) (lf 120960977551514) (lf 3522857)) (node (lf 12819095707) (lf 139100906021037) (lf 132506789404841) (lf 3539301)) (node (lf 1384489) (lf 97926090784102505085681668) (lf 132507192090831) (lf 13422878792))) (node (node (node (lf 1695903) (lf 16107880560) (lf 1695903) (lf 1695903)) (lf 62126769446957) (lf 16040714439) (lf 3293443)) (node (lf 101715094462601) (lf 136902151184553) (lf 139103053717661) (lf 3424567)) (node (lf 6644080675) (lf 4362592303) (lf 8855486620552901755048) (lf 3391859)) (node (lf 8560118009301034107016) (lf 8412670172896167501956) (lf 141303419363565) (lf 12886089792)))) (node (node (node (node (lf 1335431) (lf 14362673192) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 128106595147973) (lf 2040039)) (node (lf 10403094675) (lf 3557187603) (lf 1531270608053633044) (lf 3244303)) (node (lf 120409073868947) (lf 103366643761306) (lf 1603340847750348836) (lf 3162439)) (node (lf 125905424130211) (lf 141300197744825) (lf 13429788193594314162220) (lf 3506559))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 129207314784459) (lf 68726792364093)) (node (lf 117108525670547) (lf 103366442524836) (lf 119311441764505) (lf 3178785)) (node (lf 14832345243) (lf 68723839311901) (lf 13208364209366475784230) (lf 3318163)) (node (lf 56628003282983) (lf 13356277955) (lf 139104127590605) (lf 1917061))) (node (node (node (lf 9887797121271134814212) (lf 14362935368) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 14027432133) (lf 141303956250817)) (node (lf 118208171532435) (lf 3825541145) (lf 8389369941) (lf 3309867)) (node (lf 2214830105) (lf 139101174472885) (lf 136905372803301) (lf 3457383)) (node (lf 10920724719606218145800) (lf 117111478853827) (lf 131407411994831) (lf 15301927012))) (node (node (node (lf 270353) (lf 2031834) (lf 270353) (lf 270353)) (lf 91882494649641645491191824) (lf 7583965257) (lf 3449251)) (node (lf 119309428007061) (lf 1116998273120764056) (lf 761889) (lf 3440955)) (node (lf 87650737709102135901454371) (lf 4228341807) (lf 130307900137643) (lf 3252619)) (node (lf 1342104577880981547) (lf 1468229558381068294) (lf 141303419347177) (lf 15302008932)))) (node (node (node (node (lf 1597603) (lf 16644374568) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 119311039013001) (lf 17249018089)) (node (lf 29138736029715) (lf 3959840787) (lf 121510599237781) (lf 3178773)) (node (lf 2214830107) (lf 35738222026797) (lf 130307497435301) (lf 3408201)) (node (lf 99517413531813) (lf 141300197728433) (lf 132507057873101) (lf 1187973))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 129207314768067) (lf 1711436585126035516)) (node (lf 117110136316053) (lf 846777897163456660) (lf 136903762026649) (lf 3178789)) (node (lf 12684861589) (lf 95509714830349899919622172) (lf 15503777959) (lf 3490145)) (node (lf 88859811084653856798556166) (lf 1613893) (lf 8855504637150434525356) (lf 2031749))) (node (node (node (lf 1679533) (lf 15705210964) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 15906480325) (lf 141303889133760)) (node (lf 1253401) (lf 35737953443865) (lf 68725718556749) (lf 3375413)) (node (lf 106113677910169) (lf 139100905971869) (lf 136904835899561) (lf 3375473)) (node (lf 128104447402149) (lf 125908377182403) (lf 1080995317645164718) (lf 16107044871))) (node (node (node (lf 1319057) (lf 16644866148) (lf 1319057) (lf 1319057)) (lf 106114751783081) (lf 132505178579145) (lf 3383707)) (node (lf 7969822190145161576584) (lf 11584834534455804051498) (lf 6778806339) (lf 3309885)) (node (lf 93469629776035) (lf 105565935583406) (lf 1071986469458493610) (lf 3375485)) (node (lf 129204227498147) (lf 118211393167559) (lf 132506789224625) (lf 2031633))))) (node (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 8486466157489772093574) (lf 9445818464107209818288)) (node (node (lf 1812111379) (lf 16108044400) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 5704933395) (lf 3195149)) (node (lf 120407194837147) (lf 105016045559979) (lf 1876069) (lf 3473729)) (node (lf 55528357437477) (lf 35738356260913) (lf 62129722662989) (lf 3506557))) (node (node (node (lf 565253) (lf 14362771508) (lf 565253) (lf 565253)) (lf 15906218155) (lf 8560262142083443769480) (lf 16711884985)) (node (lf 46732801187861) (lf 11363464596172608782372) (lf 118761551593620) (lf 3408153)) (node (lf 6241394717) (lf 68723570860085) (lf 1062977070777794724) (lf 3277139)) (node (lf 8412490009117514285188) (lf 9445602264933595545760) (lf 139104127639757) (lf 13422862408))) (node (node (node (lf 79791760605864921497911300) (lf 14362869824) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228243495) (lf 6241755205) (lf 140754468700348)) (node (lf 7822230220957885309060) (lf 1396149972701069334) (lf 14765744330) (lf 3408169)) (node (lf 10805829783) (lf 103916399665325) (lf 128108608659625) (lf 3424613)) (node (lf 1035920284480454790) (lf 55530505183301) (lf 7584210991) (lf 12483354682))) (node (node (node (lf 1433735) (lf 15302574180) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 16040730831) (lf 3227907)) (node (lf 84122774184073) (lf 136901614280873) (lf 139103053766861) (lf 3522869)) (node (lf 1335331) (lf 1564735) (lf 136904835670185) (lf 3506545)) (node (lf 8560118009301034123428) (lf 7822338331541218279556) (lf 1657386792662171696) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 98967321215016) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 1477224663142154248) (lf 811059)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 434227) (lf 46734814781461) (lf 3326221)) (node (lf 102815008776339) (lf 104466222637226) (lf 1603340847750594596) (lf 3195205)) (node (lf 88255274378863047984037892) (lf 11806208975238511067168) (lf 68726792429645) (lf 3408255))) (node (node (node (lf 1613957) (lf 131953475846196) (lf 1613957) (lf 1613957)) (lf 12684992677) (lf 120410416455883) (lf 136904835801273)) (node (lf 99516071190675) (lf 11363464596172608667668) (lf 118761685827734) (lf 3195163)) (node (lf 10805813403) (lf 35738221977629) (lf 1612349146651181094) (lf 3473749)) (node (lf 2751782947) (lf 4765294659) (lf 132507057823917) (lf 15301910628))) (node (node (node (lf 7379454313395251101828) (lf 131954281152576) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702695) (lf 13758980293) (lf 141304224751857)) (node (lf 87421443301523) (lf 3825639449) (lf 14698496154) (lf 3162411)) (node (lf 12819095703) (lf 139100906021021) (lf 136904835915977) (lf 3359079)) (node (lf 26940786663461) (lf 97926681079912863791333380) (lf 132507192090799) (lf 1753095))) (node (node (node (lf 1695919) (lf 2031830) (lf 1695919) (lf 1695919)) (lf 62126769446953) (lf 1071971074416656582) (lf 3326211)) (node (lf 101715631349909) (lf 136902151184537) (lf 995415378645057692) (lf 3473719)) (node (lf 2886000675) (lf 532543) (lf 9150634525732254580904) (lf 3424627)) (node (lf 1400875) (lf 1630279) (lf 141303419363561) (lf 1753105)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 119311039013061) (lf 2040023)) (node (lf 10403111059) (lf 483379) (lf 12544200348022960848916) (lf 3260687)) (node (lf 837756402579759250) (lf 104466155389082) (lf 130307766132933) (lf 3211591)) (node (lf 99517413499043) (lf 141300197744801) (lf 13429788191944442740780) (lf 3539327))) (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 1433647) (lf 120410416439491) (lf 208915598770268)) (node (lf 117110136283283) (lf 103366442524820) (lf 119311441666201) (lf 3244321)) (node (lf 10805813397) (lf 68723570810925) (lf 16040927463) (lf 3375457)) (node (lf 6912548903) (lf 13624713411) (lf 139104127590573) (lf 16107044869))) (node (node (node (lf 1417361) (lf 15705112648) (lf 1417361) (lf 1417361)) (lf 12819226795) (lf 14832771277) (lf 141304157634800)) (node (lf 711652314142883974) (lf 35737953542185) (lf 6241820701) (lf 3178801)) (node (lf 4362346525) (lf 139101174472877) (lf 132506789388489) (lf 3309933)) (node (lf 10920724719606218129416) (lf 125907571876035) (lf 131407411994799) (lf 15436144742))) (node (node (node (lf 401425) (lf 126459138850916) (lf 401425) (lf 401425)) (lf 91882494649641645356941328) (lf 114912858317001) (lf 3482023)) (node (lf 6789122479188201341064) (lf 1116994424494424216) (lf 663585) (lf 3506491)) (node (lf 11208532131) (lf 516143) (lf 131407411765419) (lf 3449251)) (node (lf 102816082665643) (lf 113812943986883) (lf 141303419347153) (lf 1916945)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 8560262142083443769540) (lf 17249018073)) (node (lf 29139004465171) (lf 1482805) (lf 119311307415701) (lf 3227925)) (node (lf 1946378261) (lf 35738222026781) (lf 129757943210180) (lf 3424585)) (node (lf 125905692598437) (lf 141300197728417) (lf 132507057873069) (lf 10201636888))) (node (node (node (lf 1630343) (lf 15704997946) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 981897982156300482) (lf 141304224653533)) (node (lf 117110136348821) (lf 4228276263) (lf 136903761928345) (lf 3227941)) (node (lf 14832345237) (lf 106115557187765) (lf 1071984270166769830) (lf 3514795)) (node (lf 96218610196643) (lf 55530236715075) (lf 9298240007367613317292) (lf 16912523388))) (node (node (node (lf 918828892453732484) (lf 131955623329876) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 15906611405) (lf 3162371)) (node (lf 18143619768341) (lf 106115288703145) (lf 68725718556701) (lf 3391797)) (node (lf 106113677893785) (lf 7084401006900703232156) (lf 128108474212521) (lf 3408241)) (node (lf 101716168335497) (lf 117111747322053) (lf 1076488969238724782) (lf 16107233392))) (node (node (node (lf 1450129) (lf 138553766936676) (lf 1450129) (lf 1450129)) (lf 132503030849705) (lf 941365585509941392) (lf 3178761)) (node (lf 7969822190145161560200) (lf 11584834534455804051482) (lf 6778806307) (lf 3350935)) (node (lf 1351717) (lf 105565935583390) (lf 129758144315562) (lf 3391869)) (node (lf 129205167038635) (lf 127007486189767) (lf 141303419117745) (lf 2031761))))) (node (node (node (node (node (lf 548899) (lf 14362542104) (lf 548899) (lf 548899)) (lf 837765199746654370) (lf 8486466157489704943750) (lf 9445818464106941382832)) (node (node (lf 3422724115) (lf 2031850) (lf 3422724115) (lf 3422724115)) (lf 7084346957107568115856) (lf 1522262859110170642) (lf 3244301)) (node (lf 102814874558611) (lf 105016045559963) (lf 59930162520101) (lf 3522881)) (node (lf 55528894308389) (lf 11806208975238779568176) (lf 62129722662957) (lf 3539325))) (node (node (node (lf 1122437) (lf 125356405981236) (lf 1122437) (lf 1122437)) (lf 11879686309) (lf 8560262142083443753096) (lf 141303956185305)) (node (lf 83417800140907063963435012) (lf 11363464596172608782356) (lf 120960574849172) (lf 3424537)) (node (lf 4093878293) (lf 68723570860077) (lf 1892455) (lf 3375445)) (node (lf 8412526037914533249156) (lf 9445602264933595480224) (lf 139104127639725) (lf 1753093))) (node (node (node (lf 110512261243017) (lf 125357211287616) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 7315497029) (lf 139104060407996)) (node (lf 1237015) (lf 1515577) (lf 14765744282) (lf 3424553)) (node (lf 12819112095) (lf 103916399665309) (lf 136905372803303) (lf 3457381)) (node (lf 1035923583082487942) (lf 55531042054213) (lf 7449927727) (lf 12885426183))) (node (node (node (lf 1695879) (lf 15436791910) (lf 1695879) (lf 1695879)) (lf 62126769446959) (lf 13893198023) (lf 3260675)) (node (lf 119307280507029) (lf 136901614280857) (lf 139103053766813) (lf 3359031)) (node (lf 2617548835) (lf 4362592315) (lf 9150666052579048063176) (lf 3539313)) (node (lf 8560118005452542083208) (lf 8412634141899923931268) (lf 1657386792661942320) (lf 11275477032)))) (node (node (node (node (lf 1597573) (lf 102265856147496) (lf 1597573) (lf 1597573)) (lf 3288703019) (lf 1477224663142137864) (lf 679987)) (node (node (lf 5570256915) (lf 16913465468) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 1531274456545771588) (lf 3162383)) (node (lf 120407194820755) (lf 104466222637210) (lf 1603336999258325028) (lf 3227973)) (node (lf 95119098552483) (lf 11806208974138999439392) (lf 68726792429613) (lf 3441023))) (node (node (node (lf 73735) (lf 16644472884) (lf 73735) (lf 73735)) (lf 15906218149) (lf 129206509478091) (lf 1153058409375531192)) (node (lf 117108257235091) (lf 101716973625493) (lf 119311441764553) (lf 3244315)) (node (lf 10537361557) (lf 68723839311925) (lf 1612345298024710182) (lf 3490133)) (node (lf 56627600613411) (lf 5570617411) (lf 139104396091597) (lf 15435874309))) (node (node (node (lf 368669) (lf 16644571200) (lf 368669) (lf 368669)) (lf 12819243183) (lf 14832738507) (lf 141304224751809)) (node (lf 118207768879251) (lf 4362543145) (lf 1810525) (lf 3195179)) (node (lf 855771900802187414) (lf 106115557138605) (lf 136904835915945) (lf 3408231)) (node (lf 10920724719606218145828) (lf 97926681115943859833552900) (lf 132507192058063) (lf 1753223))) (node (node (node (lf 927837191354318982) (lf 16913186940) (lf 927837191354318982) (lf 927837191354318982)) (lf 91880723694654925561987088) (lf 1712209) (lf 3350935)) (node (lf 119307817394325) (lf 136901614182553) (lf 1135028616360984732) (lf 3359035)) (node (lf 3422871587) (lf 4362592303) (lf 9150666052579047833768) (lf 3506547)) (node (lf 32438613270563) (lf 56629748359235) (lf 132507192074417) (lf 1753233)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 128107132035269) (lf 1892567)) (node (lf 84672462880915) (lf 417827) (lf 1531274456545656852) (lf 3293455)) (node (lf 981886983952629915) (lf 1548349) (lf 130307766132901) (lf 3227975)) (node (lf 125905692565667) (lf 141300197728441) (lf 132507057873125) (lf 1089543))) (node (node (node (lf 1122439) (lf 14362820666) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 129206509461699) (lf 208915598770236)) (node (lf 99516339658901) (lf 101167217803412) (lf 136903762026697) (lf 3277089)) (node (lf 12684894365) (lf 68723570810909) (lf 16040911015) (lf 3440993)) (node (lf 6912532515) (lf 13624729795) (lf 9298240007368016167116) (lf 16107217008))) (node (node (node (lf 1417373) (lf 16644636744) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 15906513101) (lf 141304157634752)) (node (lf 963857191877664902) (lf 35737953542169) (lf 8389369933) (lf 3211569)) (node (lf 4362346521) (lf 139101174472861) (lf 132506789388457) (lf 3342701)) (node (lf 97318121824421) (lf 117111747289283) (lf 1080995317913796814) (lf 1916935))) (node (node (node (lf 663569) (lf 15705342052) (lf 663569) (lf 663569)) (lf 97318524526761) (lf 132505178595533) (lf 3514795)) (node (lf 7969822190145161576596) (lf 1116998273120665752) (lf 193520221159456) (lf 3522875)) (node (lf 11476967587) (lf 106115691405487) (lf 130857723322570) (lf 3187075)) (node (lf 129204361732267) (lf 118210990497987) (lf 141303419314385) (lf 1917073)))) (node (node (node (node (lf 73733) (lf 102266661453876) (lf 73733) (lf 73733)) (lf 11879686315) (lf 7969930299079227113608) (lf 17249018041)) (node (lf 46732801122323) (lf 33538930286613) (lf 121510330671253) (lf 3277077)) (node (lf 4093878299) (lf 68723839311931) (lf 129757943210148) (lf 3457353)) (node (lf 125906229469349) (lf 141300197630113) (lf 139104127639781) (lf 11275378728))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 3154468903) (lf 1053955576194228418) (lf 141304224522429)) (node (lf 6641530511650192507012) (lf 1396149973103820838) (lf 977398781112287384) (lf 3309861)) (node (lf 14832607389) (lf 106115557187757) (lf 132506789404901) (lf 3195235)) (node (lf 127004935774371) (lf 46734412128323) (lf 1957999) (lf 1187975))) (node (node (node (lf 148437156888582) (lf 16644735060) (lf 148437156888582) (lf 148437156888582)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 3187075)) (node (lf 10330428896601853558792) (lf 106115288703129) (lf 121510733455565) (lf 3424565)) (node (lf 725166411895472272) (lf 9298023808194401632412) (lf 136905372803273) (lf 3441009)) (node (lf 97318121808009) (lf 125907840344261) (lf 1974385) (lf 2031623))) (node (node (node (lf 1712273) (lf 15705358438) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 1080978823360118928) (lf 3211529)) (node (lf 1269787) (lf 11584834534455803985946) (lf 6913024067) (lf 3375425)) (node (lf 29139809902627) (lf 105565935485086) (lf 130857655943338) (lf 3416479)) (node (lf 102816082649251) (lf 118211393151171) (lf 9445818464107210014928) (lf 16912449553))))))
set_option maxRecDepth 524288 in
private def p2466332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x277601489dc936711344d94953805a254a32ec4f909fe1404004818d0cba1ddc35d4a09843e0a2a503c15705ae0e22502c04701f5280e21c857c940305741d549ff8c02119430449fd8872174c2bb49fb887211b24fcc3750c9527de02380fc93eb15cc26549f3854a1b7e3ba86de93e3067428f412d825a0e924f7c59b0b3a01724f6c8a90c851a3e0fe830c881b1a3c02f43cf881a103c1d683ce93d7136419b86388493092412382be93d3028419b82a68d17014c399868a93cf182c28549e58c02115c30349c7938e178a330c6610011198e13780530cc61b5a387c7730e1d278e11d8239057d1c363bc870c93c30d0c32149df8aca12f431749dd812604bc06149db82ee06a24ecc04701e9275e110830c93ab06dc280852c93a7081418649d1833e1a624e7c85f139b185442c498b828604b40af474d93161d324e5c437077127262f289c78c6e23bc3ae491b87be14722dcc315061a04c445c45ad8b5a246a2dbc5b700b616e2389c7770e251d463ba87510a59271614a837105f92326270864506fb131c26282310262232402e437b86fa01a41bd498f931e22924d5c9ab0ea1270e27584e900b9270602c805b06b926fe22b847c937b0b3c4ddc29506ce0afa3b5c76b0c2126e60c9851e920f00ec48349b78aa61492472c18711ca24aa4dac4f910fd1a3e3bb868e91cb239415249b3876a10fa3d7c52b0f5e142a4d8c029005a129a4d7c28f054924c6247872d0a1d1e263bd878b0f1224c2395c7750e5519c62f186710eb925ee44c850c8e8b1dd43a246a78eea1a9a3f7c97b0fdd19ee2c1867b12191c763ba871c935b1bac16049ab8eea1e3c32549a98b7e15e24d3c3c7092d26961b2864a9347055c27b49a18c2a1fba3b0c7630ec1102e239840a933f186c321499d8aaa244a4cdc19f0a8a14824ccc3690c951fde2cf87f6932f151428e46938d26017a4cac53f0a391cf62df86048e771cf439d49678032044c4b34917922e0a923bec3250c7119ee3a6867b0ef618d2338c6710efa18d24c9c60d0a5926463c386e50549263e2f1898d8f12262e3c5875a9313176c2bb4987925a18e24c2c28d054925ae1f6896a92ff02644bf4983816a0ae24c0c2f101760bda4bfc3bb094924ae0c388cc8dcf24ac373497d839a17924bdc6150ff925e605182a892ef13e44bac1b50a591b0e0da86110a5a1b0c3b54973857e1e3c375c7750dd525c63c7896f8eea1d424b6c28d054d25ae2df852a92d313842624967887e1332383c3890cf319e4383489991321d124b2c4730bc517a623985e892c70f1428549618b02191a4afc4d512bb120c24288ae8cc31de433048b7916e017a4adc0a1054d1a0e341805292b3061c46748b58146124232fc65f1169255e18b83a692ab0cbc31c47238eee1c8a4a9c3b5089a0fa2478c65112a21cbc2d788f092a3191432184eb1209253e31c894d8ef619ec3c488a48e5f0d5c397494b88ae114c28e4949919210f24a3c45907c9251622c83e8928324f42d985b51281250e49e85b10b5e250645e805d127f0d5c322493d8c82190c1aa88bc927705140a683a6917b139c45e493988d21184303493786a60ad249ac1bd03cd1c7e3b1871e926708b402e493186da192a497c635125b238c3bd492b8f161d02494c22d056d1ebe46987408a8f151c2a987ae924f13843234925833e155c491c5970a3d247e48f87b88d330cf4159466f80be19bc34c4921864a0bf23d7c7af122a1eaa48fc6150f4d19ce36f82fd0ce61bca48ec3490c8d246e2d5805c92330d4c32246cb8cf21b2a363c7750d8d245e4888638922b009401188de92270f8428e49058b5e2412488c8990dbd243e44c872a921b170427c852a921713e4297490989f21704296490784b201ba37cc6dd0e010cee37c833a8dbb1dfc36e47438efe1d0a482c5b100b91aa639e86a892070f7425049018dce1e2c37f46ab8eee1aaa348c05f02021a44356c7790d5923fe1a4830e91fb0ac429148fb833e157428f48f987c60172364c31f0c7119d633a86c891ef10e426648f58b6a0172479c6ad0ef21a82478c4e90c8123be3bf877c83a31b9c33d81d091db22ac36d46c38ce21d3a0e8c6c303a123ae0cf82b291d310ec26646e58cf21b923a3c67b0f12192a397c35500b919de33b872e8e5b1d1c3b1872c91cf0aa4397873d0dc51ca63bf872891cb231437048e38f161e22470c6690201237e27c850e91bb1b5432f86cd03e1236e17d86ef8cf61bba46cc02300420aa2390c6770e411c5e2cf86428da31dcc38b46698d6219a436881f091af1d6436848d5851e0c9415248d38f161d32468c45900b9233e1e3850e919b13e428648c9889e232206ec28d0f121e3c33d86730db61bfc37582a70712037416048cb8a42147c22d85ad00b9232622886408ea71d8c3a948c78226131a462c6750e8d230e0da82be918311742bb48bf813e1242456c009031222b245ec4e500b922ee1a688a8917315e42bf823108a2017245bc6910d0b014c331c6630d0922d632e8008916710ec2be48b1814a22be00488ad80a619743bb868291571e2c37348a98b4e169402e48a7867a0c3a452c3710c95228e2c188a1865e18da44fc1b703722276004805f0cc21de4348489b8d22017a44cc6730f01225e1da8576912b02ec2524893833e1482448c029012604bc08a806100b9) (ReplayFast.packedGroup 6 0x284c52188d90f221d843c687eb0f2e1e643ec47eb8b02250c45488850fae1fd452646af914a291c0c1818700461e3c3c886df0ec2290c35787a30fa21f4c3f787f08fa7139c49f47d18b021e5c3cc87ad0b5229343db47a38c8619041aa87ef0f5222f2357c78f0dbe290c3c686f1030605fc14786af06e60da43d187eb0fd21f1c44d837d1496190c18b8a3b054d1abe3c786df1486061c35787d10f461fac525837c8fa31e5433c831907120e1c039826d0fa61f442d487da8d5f1e3c36f8a430f1a1bc4375828f0c860c5c15382fd013e028c08086af0d46032c16047a98c2a1ea2527c61510c91f66286860b0fb121e645488768f671eb42cf87b28fe3160448289410fa21fc443c8a4d8bca178c13287c89497139c524c7a31152212a523c61510251be60518a070df20a9a522c8a90fcf07ec2bc479f8f3e1f9c3f2881894870a3c1918a41814a0a9a4e8c09f02d223823e9c7950cf21e34378878f0dbe0a3c1b4831905fa0bec1538387010a040411b87d2919328644e888c9111d28fe00a8011007528f6153811d05f928ee35686cf03e20c0451cc085020128ce2cb8a32946f168c2914a35807e103a519c53f0a3d2326464885e9463161423885e29193138432089b10ffa2322517c1870a25274650c89d1145b1854437411b8f2a19e43c686f10f1e1b7c14783690632046a4e8ca2d13991a46121869086fb19141be86408fcb1f9427284e713a128b64d08a2b89c219044d888c894531ae43ca4a27830e1f62512c4d509a21a12509c28f1425288e1548a218c1612342874a1f8b822292476c8ed0ee5239e16c80a311ce22d250ec483090a197a50dc8470a82212250cc8630c2a21ca50bc615103525fe0c387430dba143c4bf82a8942b12cc25041a38a42147411781a29297252c1444a13864228460c182a4941f185443149498b3e25244e1864090ab22142398854929316d4321822d0446148c2bc857d07b611a44a44a0d84da0b541c34a0b85da18ba08dc2a705fa281c1c4811b1413021408080a90d3a1aba4f0c373116d277e3f284eb09d22746454872f0c851db6136876c90030a3c37b47e58c8219141ab88a88fc31a8c34947dd82b219b435b47d9851e1ca436e86f7055226bc27d84fd014a027c190865f0d0613443eac3c9091d1b0e27c86c28fa71ab444d477386321dca3e7c295057d0d9e1b3831f070d1f2e10285b88f9311c445b47c5882a106430147c3817a0d4415a47c18b5a01741f185228f7f095c12d817a8f7b08144f785788f4b27bc2bb479d8f3a221203cc5ed0be615da026c07900991e8616782d110011e762c188768f37129409e84a08f17087c2bc4777802e1dda3bfc9110c6d1dbe0bb876e8ef3061c46a4777816a1dd615b82b5045a06923b9c28f05aa061c152477188760ee22bfc577044a15fa3b7c22103451db614a8367059e06d415f8901070d06160c288cc803b1edc00e476b8f521dba3b4c7a30ed91d8e3de876a8eb31eec3b4473f8f661d8a399c7a50eb11c963ce873e8e171ec439947098f5a1c9237ec79f0e1501f63d08708806f1e6c37e4027804e00da015c02b13a101be125807c809b009c0264049804e0122025c0270095010e0388042808301c4020404580e20112021c02f008501060178040808b00bc0224015802a01ba009c01300dd0046008806e803b1f7400e476f8f9e00723b6c7c900391dae3f2801c8ed31f8400e47638fb200723acc7cb00391cfe3e0801c8e671f5400e47258fa60072385c7c300391c263e2801c8dfb1efc00e406580ca0072031c063003900f601e801c807700ec00e4037806e0072033c067003900e601c801c80a71bf402940098dfa002202fc73300bd19ae399866a8d131d64344466d8eb219b2333c7590ccd19963b986648d7b1dcc35e46a38ee61a8a34ec7730d391a063b986808a071de428146cf8ef21b3a366c7770d991b063bb86c08d2b1dd434a46f78efe1daa378c77f0de11a363c5868c87631e2c1d846b98e121bda0b9c76302e518463b886108d2f1dbc30846958eda1842346c7690c21140e39f8502890f1c9424343b18e160ec20b9c6b902e5017e34b805e8d131a5402f40538d1a014a343c68700a519b63448052801319b4004466b8cd60022333c66700111996332800881bb0b3406e47af89f21eba44fc033113d250e32889428cbb008c32e49db85de277a065c031019509ce03a827284e301d4138427580ea09d20acc07302b102a601080a884df01d4137418b8046062a0c6c023031906ee01981ba87e300d41f843f3806a0fca1e6c02507990f2e01283ca8087007c0214041803e0102022c01f0089029e01080a693a308844ed49bf8c9e27824a3c2e10d3101f603e8a08928b0b744e8407f80fe26fa240c02d128d11fe0168944880f00f42034403807a100a202c03d0809100601e8400809b00dc026447d80fe1202144c07f08f902fe03f847e805300a405f40c180520302061c02901850a1e03e828882c701f41434049806e012203dc07b02c5012e01b804a82bf01ec0af40d58072035206bc03901ad071e01d81c681b300e406c43e5805a0f92062c02901890a2e03e828a82c301ec0b041c5807607120e4c03b03910fa601683e887cf00b41f343eb805a0faa0d4c02b0351069601581a4834f00ac0d341a38056068a4c5c07b1315)) (q (ReplayFast.packedGroup 6 0xa3c01682f90912206c447887310da046c1b884e1109e10fc263865101b60b64348888b00c2129c25783bb10ae11cc51a46db8632281a08dc2d502351ade2cf88868d67056434486b68d2304bc0498028800b0014147802d05f2206c447887310da138426380ff06e2192c21f8673109e194444585c10fe119ce1478319140e0bf43788700887f21cc436880b059612cc03086db11560afc30b81b51101018627089b10942128c26384c5013204bc0498115076a1134153806b00c20c5c21f88a90c8d01c614782a705fa0bec04f8690800b21cc016807100090c862cf864680e3206c038832110bd0c8e224868486431fec16c84cf051e223c3dc87df098e03fc52e864b0306213c328888b0b8a226c51283210ce6284a038c85f0ff6223c3dc87df06e20b2c45287a906320c844278a250ca2226c2e2888a800b00b440d832310be0b6414780a300e2223c3dc87df06e20014452432390be1fec147888f0f721f7c1b882cb114a1ea418c83230642213c328888b0b8a10343e486b302b213dc39b872b0dd622fc1244031806200cc16246e38b3e148a281c28f0646256a002c183109e194444585c5000a1cac36f88bf1426290c154817f0fd5060e14786f8800b0b6405180710f721eec3fe87df0de6226c0c185bf051e1704443800502320c8c45481ef94be0bea002c8870fbe0b64051807111361ab439b86f30f720a3c3e484f7000a0aa43db86e3060619dc0f687ad0af2167c43d40058d9e1ab4147818702fe07c43e887d306061c9c080868d000a140a038c07700e601c427b80e10d4e1cda0c1c28f041a0c840c188bd11ce131c3e880ff03dd297e0f6857894bb19244524a59864e18dc10982fa805b00b43fb8a58830b163c0c24a5b86d2294a52cc02d105d295e25c8a1a94ab112c1444a53863e29460ab83888117022c08048db848207c2016c02d06e2236c50bca171025236e16588da9497004c3ac48db851e0c9451e8a491496000648f80010ef318543f64001864a18dc46d877d09ae28f414787790cda000401886b10582040437486f105f928f6147832514792926147832514961fec3dc8a4894971e043bd86df0dde238c4d78a13054e0bf417d864b02fe021412188e094931f7c3bc4a3d93d61e043bd86df0dde28f251dc9eb122227a24dbc28f064a1de43c0877b0dbe1bbc47182a705fa0bec325809b0d211de614783250efa18dc26b88db0d0a1a2c44d87550ef2192c3c7878d0dbe1bc44db82fc8ef30a3c19282430b8a0bec2c886f30dbe1de246dc28f11b508460b4821103e1289e25884bb100d286e1f084a093a30f6c25049b7851e284c153866d010a26863588100927f0a3c3c0877b0dbe1a5437782fd05f605c40f8804f0306040404f82aa91b7284c10988db0db5239605282aa8cd323940bf866891cb0a3c52182a711b3027c08048bf890a22fa3f5c40d0fd6226a016c02d11931fdc4174879905a170441447f78c2a20923fac6450c8616d445e47f381060b023f5c683077e19823f0c4fd09f61982016c02d0f2d1f4e51288b50fa3120c24286608f6f054c2798101090a239a3cfc179040d1e5e516888e805b23240168a188df30c6437c448d82020bf2016c02d1036123401682d5109e1ff43dd87d3127a22a4443448d805a1e5c3cf8371091907be0f78300891b1f443f0864b0f6e123437088c510da1fac2c0892b0fe3185c44047eb8ffa1eec49e448d8ff61f7c14782a9013e028c24686e90491091e11e8247039d12363db87fb0fbe1ff43dd87b90e86123451347e18f6e1fec3ef87fd0f761ee4147878f0f1a1d1436f8a27091a0aa23e8c1870f6f1eec3fe894110f51236305848d0a22160449e47ad881a226c3418a250792125a3cbc02d0f2e213a1dfc483077e123a3cbc02d10360da43cb864b051e0c6437c87a9851e1f7c3fd87a90db622ac37782c10492022c17e47a9851e290c153809f0fbe1fec12487a90dd1092616082490fc2032a3d4c6f105fa1a4417d47a3891e0eec2914797909e1e3c36f8a1314860a3c3ca86790f1a1bc41b48319070e0bf417d89af054e098c4e8402d948e0b2c01646af813e124a016c02d0f4626843d487d311520df630a8868805b291c357802d051e1fbc32487ad0f2e1bcc381837d0c8a0c5c3d9c2fd0f6303fc263437d86fa160414784e714920c6447287b3120a184c3d847ad85f216fc14786430c820c5c4e084e7135e0d7436d86dd0452088c377870105fa03fc3d685bf0f6615e442547b3870e09b43ec47ad8c0218142af828908c213323ccc3c70a251e5e36f89af062e0c645258644805b05f40c387990f2e190c32083550fde22f401687ad0a4a26dc2a087b70b821ec23ccc1870fde1e641bec7b30fa216d445e837c8fa31ecc1be84e710f11e660c3817d05f2190c32084e706ba1f4442387990a3d1f463218229062e19240c385bf0fd61b743808387149e09b43e887d88fd7190c1148317030605fc0c385bf051e290c153809f149e1f443ec826d0b8a0e1c38086f105fa238417d47d98c2a21aa3e8c5530c011e664238a1b0aa6170442647978f661e5c3fb87f28f2f1f4c4a088788d5f291c35788a5051e1e3c3c886df0ec223645218a13135e0c5c18c86450c861fbc2738a4b0f2e1f443f847978f1e1b7c4d783170c86160418c86450fde1d1452584e7051e) (q (ReplayFast.packedGroup 6 0x1c2c39986fd8b8211cc4c7462b80160d6c00e803d004e019c17382e50e4a1bf40d2826d057202f409e83e90c8a18ac05f841f0fd61ccc524870495070d6c3ac82e10c9e1914540c13d05690ce61e483c30671091e0d982470a5929fe0c08291055123562b0862e85b30b6446a45d58baa297a195c32b03120ab253ec12b003913ee1d283a10bf219521dec3bd09f6143a53dc4d314d2183c45a4a7991de1c0211cc245047105be0b78167054908e611c8386915f0a6424286f68bc3020c457438f8bc20e3a53bc625056d28461958a1094eb0cac1528215070d29ce25984a494e309741bf4a6f8dbe1bac33c82a5057e0734536c32f070d29061968a40828b051406c4a6b87861992534c32f0146134c15386df0f0225523fcc6530abe18ba3ddc4d30c69003e19a87f8801b136c31a400b801e0034005876b0c2a1eea1c8c2b707220ae2533c3430619299619e830c94c7094414349e393c6179a530c1810fa1297e101857894bb0db415f473d8552142424b418b943a1aec0c5471f89f206d43e786e90dda1d0c33a871f0ea6142c0e9840f0a5a1604130846f0e7913f627d84fd0cbd29460358400939317044e44a498ec217a23bfc77f054d291e3c08636948b16642bb4a3d87920f0c4574a3b8b46168402e4a3581760ad2513c55f084d256e1ac835b00b92346321864106b20d6c46849338c86190428f813f126522b61d984068fef1e043a2850a8f5f0894189474d861e0c5411183628e2b0c3c11183148e1b0c7c3b646fb833e147a35fc7430eb919ee3a286df0a1a0f2e30682a4875b067c2d185a105660adc09d805c8673060445642bd866a163c31b421b89fa0a4437b412b8b0613e42e086bf0c961d3415e852b0f5e19ec3a7896f004a11143a188ef0ebe233431b895b0bca04ac10d868b070a1b6437d826f12560dc419c42bd8b821afc32584f90b0600d451387f70ebe1d743a2896f11de23342858915121218d41d682bd0e2a0fc215ec44502ce1c3433083cb090a0af434a47f78b821afc51380350c961d3427c858312b6178c33787190fee142c462878309e218d23fbc3ad07e11afe2e084f90b061e3c3c687910e8a25bc4778761119a142c48a89090fee18d431b895b0bca086c0b38445047204ac342868b0dae1afc13788a10315289e5138a2f8fda18543fd4a278b82160c4b280350b8213e42c1875f0eba1d6c3a288ef11c6233428589150c6a18dc325821b078a04ac45b874d8b82160c122823b12121d342f2469985be1a6206ac14901a9284e04d8293054d23e625184a5027e23e2507c3dd0ef128360098015007126561f1899494131664443416b82d606323a3c7470ef527361148286936f160c2f142638d16098a35cc6b90f0d26c633b869692fb104c1d983e692c31d842f1495b80ee01d42f3493f86e624462e2864a91eb16cc47a48f38792161451748e785aa213a472c2db14b5235e3fe88910d06135c2c486349123136442ec3290c711ff619387f98b1618da3fbc9090b0625f446647f1864e18da3e3c0010fee1f1a3f5c2db02ae0e323f4c1b50f9d140628081af0a591f6e25087c9876a11341f347c7800220ba3dbc691094d1ed61b48a508f53133c25146818d021a1a223c471088e178a3bcc4af09411d5625984a282ff1384251417182e207c202ac6df054d00162c485e2800300045238004806323bc374400180aa00140008371064a0a3c4e684d30efa1e043bd86eb11c6192c0188779051e1dec37782fb04860bf43c086df0eaa017c344889b0da61ac449f84850fa204040bf88e48cd3147c291855907c90b66488877c805b2444153400180aa0c94002828f091200b41b882d9059628f400087810ef61b7c37782a714120bf216cc2d900020a3c16c8a3b064a1e043c386df0cf21d5452987e90f8e26da045c3e1094900b60028055005a0c94147866906e20b2c0008a3d0f021dec36f86eb0dde0a9c16082fd010a032c479808a84d309a42c585e48eab008401182aa8cd3194c192828f05b228ec334837100021e043bd86df0dde0a9c46a8a1305fa0bec04d817f02021ac446b88e30c9617140f84669851e0b6451d87db0f6a1fe41b889b68b2301dc3e444b18d16061c131c7550b21060e16b818280ab00145238005005a0154516864f0c9a1edc3c7878d0f2a1bc433c826309621ea2131c6df051e2174426836906320b541c389af05fa0bec50982630cd11ede14787d90f520da418c82d504da192c1c385c50e061c0436f86f114260a9c4d782fd05f6021408e817f11c11ea630a88448ce711cc2f340618c2a219a02ac05500c112c61b4811b86322832030ca0f000901560028a2d06e20014244828f005a193c32684e100aa192c3c7879102361b7c3758761109a018440284bb0946026416582bf05520a9c0e6831712c21792030c28f05f20184258884480c30b640304055800a0be42df867309c226c451384c5098e128c250844d076a1a4405c80af1122045402a806b00c629144d94673805a0014326864f0ce621342e08613109119ce27087b10ce510fe25b8a1a800b001440d82cb087d1be62cb851c887f206c1b88a3d06e22922002c81b059600120d6c76f0af90016002843f1036217c3c787fb0fbe1ee436f8a4314261bac395828f06e20afc0d681b11136289445f87ea887f00143c7871d0dbe) (ReplayFast.packedGroup 6 0x190c32084e912b5178619782c9051a192c3c7878d0f2a1b7c37588ef0cf20afc1608955114229d4153816f025211242f0491986a60acc3218919045e11742dd4b2f8c9e250a596c191056516be32286410b5e256a595c20100252ca61a0833f00b92c9e1a6834b00b92c963228641069a23d24c0c2b313020ae2591c99916431e3437889c4963f07e41864a978b96173400847ef8fde2a5a542c7ef15092a1e3f78a8695171fbc5454a8f8fde2a3a524c7ef14912a363f78a8c80171fbc005495b8fde256a47ac7ef11e925463f7895092931fbc4a449438fde250a1d6c7ef075924ce3f7893291f31fbc47c47f58fde1fd2515c7ef14551f963f787e4927b1fbc49e47c18fde1f02482c7ef12091ef63f787bc8f971fbc3e547a58fde1e92009c7ef002500463f78010802b1fbc00a48ff8fde23fa2d6c7ef0b5916e63f785b891e31fbc47848cb8fde232a45ec7ef117922ee3f788ba91731fbc45c472f8fde1cba454c7ef11511fae3f787ea8fa71fbc3e940498fde0122025c7ef009501763f7805c8ed31fbc3b447338fde1cca392c7ef0e49227e2418485113d2c763f784e309be017258dc22d0351284e16b8a1294971fbc00a8a4a942319843428291142114863f7819f0df6148422d8a8a868f1fbc1a34b19845a2c5e09f835e962b08c411782ba9627296c53c8aac870b02dc16f82b486771fbc3998578842f04cc5794127859606d427c81870a1e1d043a588d311561b2c37282bf048e073c15282a9042e0e14093840d06752c464b88ac0961f15f42bb8257040d2c363f784e509ce256c4a44a3f8fde28fc3204b0b8fde193c3f24a1b8fde0f8450d851d0a421e6c22e822f00b92356175865311a92c2623383b708792c1e00d843704112bce0a48af2960b042c1894b038ac62b7a360c14b098d1aee36086ba81a7034c0314b01829a025a52ac2ef13ed11862308a5495ff1e344524afd86e20a54162482d825620b257dc1bf03cd2be61d9847e95ef0a5440f4af580ae13ba579c09502292bc61688a5a88170f1c20549c38fde00444e14aef89f2142a576c0cf018603f2458c483030222c2575c45509dd2ba6230844b017d2b9e4a984cd098a04cc22c84ee8ec71fbc009801500221d8a572c40715c7108c212845307d12b8602381ea95bf011c0f44a9984b62502534ca69100d25063f7894093df072c3e34001853a00022ecc7ef025e01722ebc5d700da1762359c60d13dd0ce60118338885710ac54c407380e61aca534c2d714d1284616a8a10932b16ac4ca407780ee226a0b8c21302e11e7e129879e9573119c55c454f82ee153a06ac09501a9118e2118463084d1c2e3f780130022005438549078fde241a4a0c01312812b761b887ce930b0b244c24adb93661312014c01700511dfe192877e95b3028c16682a695af0b344bc4ad581760b8c15b4ad3864a18da568c19f05ba0aca505c65314152a7e27c8a9e959f05dc0d24acd840a15e24f3c7290e86279a565c2e3097202ec4fb42c3851a0b0a564c3310c6d2b1e2e382458c9609145604ac585be28d20e8c1d10585279e4f3848e930f261c32544438892110c27b4ac3842e09c2560c4f90a5929ee16b8a7a957f0db427c81b5135614b24c8c2cf030e0a34197899111412af60da8750957707ac0f4817503512ae61db8400956f16643204ab586662ace26e863884d7099c1354ab18b8a27e2557c19905712ab618f8636955710ec2624aa982260c4a553c58d0c692a960e481e2918b160c4624aa394f20e22550c11309951afe23983c70bc61afc2854a9f89a60f1c462c50b118a1e0c31a4a9d81f603f404880d8953702ec25148ad884a22b42134a998b420f642bb846b07712a5e1ab8732952b0d241864a93827a120400c80c0952308142be4a8b856e0acc09d8a8a951f0acc1a3c345068e0172546c2b70566147c290813b08b62a2e118805c9223080c186825d0af108ee11d8910951318d431c858906521a0a543c30f062a04fc111805c950b117409f805c95070d2c3214a498c8a19041a688bc947f1ccc1ad86449477129c28d82b887971d1436f83cb0a1d258e2c68962941b192c11e889a8a270094011851293df22bc14b866493db0a3416482be93bf219c3f4883691a31064240426b84d622da005c00b11a1256e005895a9387002c50648f5801623d24a8c00b1475252600589ec9287002c4ef43ad80160eb2499c00b126523e600588f88feb002c3fa47e580161f9249ec00b127925060058a3e8f83002c3e04905801625223dec00b0f791f2e00587ca80cb002c03247a580161e92031c00b00c500e6005803880cf002c033403b801600ea01ec00b007923fe00589c28b5b002c2d645b9801616e2478c00b13dd232e0058950917b002c48248bb801623c245cc00b12811cbe005872e9153002c4a147eb801622f23e9c00b11950176005805c8ed3002c45c4733801622a2392c00b11750cae051815714fe0cac07087d30cfe0112382c45b07cd18ae226843c8417082c119449b827a13b424f849b083d153e1108206803b007432787588517088415c401d86a60074321407d8272057a00ec73f003a1d6201bc2b505720b940d2401d801600ec01b88a906b6166400e85a50b4e167c2c0806300ca009c541837f0ed20a2c1b6862b056a0acc09781a511fe07a403e854f0aca)))) (q (q (ReplayFast.packedGroup 6 0xad259dcb8b05f22ef409345fb8aa6157c1f3424f84aa093c119430b899a0c2c18382330bf62cea5f1c4cd17c304cc2774a038722280c4438bdd876a2dda5dcc887173307f42be4b3b8a5208cc59d85ef15b711b400a4a0387221f8c22c8adb163a280c5288b990a8a2f5c4434b998fc62b6c22c8a0314a20e441dd83e70aa2138458e84cf17ae2f02528c5570ac60f9a501c7e315b62c741c88a5117320ddc1bc8bdd07c215bc44389fd14062ee25ccca510fc62b6c58e839108b22f741f0856f17322e345e6837e971b01b45c6896700c92f763f1839115b62c7452885690c2e21a45ccc1fd0a6a15e2528c7e315b62c741c88b990a32294419f8283046607f44434a518fc62b6c2708b990a7e0f84468865717be18645ee8a5106fd2f7e0368b9b16752e663f18adb163a127c468839108b225f41f3854917be0ddc1bc833f05062e645f086189733221c0fe8a0317312f8658e833f17862b14110831301ab03542564bdf8fc611641f38549082e25f456d84e111a2195c59d861917bb0dfc0a684ac95b71f8c468839108fe1204209854315b52f6e0fc873e97af2e0c0fe85790afa2f3e21c85da96f3019c2ed4adb910e2b6c21c8b778afa0c2c2664adb97061864256814d138520fe3f5834b0fe90e463f18459107e14645bb8adb16f2156c334849f06f618541c88ba891a312644684b7996ee20fc5c185190fc62f3c1f0849f09320dec5bc8381029a0e445c3854508022f56256886c979f120446884130a860e040a68bc9895a18625e3c8410efa20ba56dc01908762b6a45cc64f11712dde3f18bcf16ed2eee09e813f05712dde41f85190fc62eec24f888706f60e445bb4b7980d62de25ddc83f0a322eec3f14bc582f601925ddc4590cd2221a41fcbd5107e1f8c5e28bc9093e0f4c5ed8b1d177601ac034814d02962f5c5e387e6940707ec501801297b7157c2a4861897b30c9418f882097af025c03147e98dd6210440d87e911012f1622c8bc497ab20fc3f1845912fa2f5420c84ad029a2eea5eac45907d61f24271849917a12f4e11c82b49677097459d483f907e2f341c04bc58f922f141f3483f8fc601b44d98bc5107d2f2e5de8888907f1f8c5e5806d136601a422c84e309c20f9c443855f0aca153431184cd022a1ddc41f888897a312b457984cc979f00641da8ada979b01ac0a589b3099923164da887b111e23144454bcb8fc62f2623f8953178b006456dcadb09992f064448b8b177b26d431a8b5f96be1e0256dc133029604523f1c7e315b62ef45e08519178a0f6c5c188c7039a131c03381fd060e15e411985ef178f14d42ed4bc595b62f045c18519177a1f8c55588c7098a1b0403384330cd2292a5e1c34705712f063608bbd15b61f8c55588c7039a13140fe87c90af201940338a4b177f157c2a685da977b1b0456d8bbb97060e025dcc0110eb12ed65d78bb507c92ede26284c70f922dec5ba4b9390f6223c5c98880976b016c5874bb384ba15da0ddc1130e7d05be0b781ba90ff21fc2e08884930708e44c1485b89a6216a5d8c28f16812ebe22683b507c9277e4ef8812975b08e415c4bab908220bc14782fc975320dc0008824974f0a3c18c82fc95b71f8c56d8ba5898e044c5d084c49747195c3028566974326cc1da806695b71b0456d8380973f185c2b34921851e1bbc4904adb80da2b6a5cec2e305692e6e20b845305112e660d38232972f0b244274b7b81262dea5cac09501aa2dec07e479d8f3a18da5c9c12b11152e4620b845307d51f8e3f186c100262e0c5c84b8d8a322e325c8c7e315b52e3e0ca8232971b09640ffc1ff02f52e2e3ce8888971304ac4424b878f8e21025c2c64b10d617044334b8384ba09542bc4b818de224825bfc11509952df6421883f8f8e20e441d812b107d2dee09781148fc701ac3f18b7980da0e025bbc55b16d5210e3e3884296eb10642514b73851e24825b5c7c710792da639786468fc701b43f184c706162da428c85570a7e2db25b4c7e300362da42af83e7089a13125b4cb6909891f8e0368b6b098e0c2c30987e30a322cb62ad8b6c8fff0b9459647e396d6184c26383070c8e18545b8412790fa1f8c3ff8883103a20c4146812696e321ac4378b6f90ce04ac43249b5936a21da5afc74516bd2db60e3817a96d72d9c5b4c439110d2d9e548888696cb254c2624b638c8e19041a1865a96c30acc15c82e301812d7e285887696bb114c1f24a7d8022292a384ca7d0e112d6e02e84330f492d662bc859b11e22c161a38b048a970a142a581e89163233c45f84971162123a5abc3590b62190a5aac4e10fea190447a8b538262131a5a8c6050bfe092c10f855702c52d3e1e8842108960ee25a6c05d0bc308e42f04afb83222bea5a5c45904710a6e14d868c969312cc5a180bb0946116447f895b168f066c15d4b4589662a6a5a1c0bb14e516564a9842080a7014c3ab859496830c9456986b905f92cfe2578a1a967b09ec0f14b3b849e181259cc6bd0d0d2cde21d8b0e966b005400880130ed52836206867d00891aee0d08a8b0a4517e61fd84ac8bc302dc15a45298bf217cc119423986a20d3c02e41cd898e1314085843300b906ee1978239070e0a9453a81cd03761aec0c6432386da14a427f85e0824b0cbc38187810f1e29b41c488a112aa0864506812506452cce1a5868e9663) (q (ReplayFast.packedGroup 6 0x18b603e85190aa615043b983e30ab6207c30a884b093a18b415b484b9536132643f84c913f9207e21c86210946213426347738ee601f2264c4c90f291dce2ac8baf09021312145c875102e21243b98828806300c436441e1851621ba04ac2b905660b9c060407d80fa025446881e109c2120420985430aba155444588810b82206c42081b506e20a54452878f0dd60b140638bd483c30784404c61710d9046e33c811a83c3025422c84cf00fa14640f085550aae120424f88411102206c44787c7175a213c3e0c6c90f021bac29a41e1812a234422c84cf00fa069c3e0848109c62c7443686550ade220444585c1111e21042678401109e09fc0f08317129d1f06440888b0b82223c42085190aba2e1c200884f04720dc4452878f0fd20b1c15944018d9224b44cc41e183c20e8c174815f00d624ec20084ac8a6b06d44de44fb8c722f64508881e812b221c27d807d0a7e0254320865b16d2113429a857689f701f404a86410c8e20243e0855716fe0f8c27d47c18c82191c40485190ade17b403c8579175e088c5a987c090130f7c2aa84fb8e5e196a264c679107a2224425881911ca202204ac095110d081e18b80990571043e0a484c8812b01f428c809509f62e3c087824f0af21dd410384c6849f173454b8b5e821f01f427d83e3012a14fc2ab8519130201a40e384c50aea131c087817b00c5081e10387c103ee093a4fec845133220da27dc07d012a155459d409580fa146457b80950a8615144fe8b3b07c613ec59085350af21dd4263820700ba2e341274b2180fa02542a18b3b07c614d44c0ca03098d13ee4c08b86812b2bdc03e8519012a15bc5bf83e3171e2c820f0c4fb03c20e9a595c0b909452c865b284c7165600440848b20812b02545c7c43909892e360fb827984f208ca595ca990eb1025603e861907be2d9420984190a32131c256809500722a665958a98909b21345bd4b2180ba07dc13b823295ef01f45c68b210a86151459d83e315ed2cee5d784c496432e3403e8b3b16fe0f8c11c8317098e03fc0988b2106c12dfe5d783e5176a15dc12b8059002e2dfc03585da96772e3459d807c971b0c5c26380ff02620d7c590c2230af216fc4208b2111492d96035884d098d2cee2ae83df15ef08e45c34a998af22a645e285da85e7012c17981e28433179c10c85e291b70c0446d82fc94a3041402e4a11865e20ca386ca11113504b6098812c85e30bc407a420780ae042403282068ae3210440d888111161c34427428b89a6216203ec28b060e01f42b8806b098a26cc3b1c4330e1719045b4865a8123024401c457185160c1c5db877684af15dc12b857c851701f4145857117251c2600887630e16004c384499f83ee01940de817a909b01a42ed8a028e7f131421c84a3176e1cfc03485da8fc707dc2bc45718aa20e42145c88700fa1ddc2b8849f163a15a45c385350af2088c1454571910e01f42b8856908321ddc1ee84a30a6a1cfa3bbc47f16c915360cd82b28a9304ac426407d95ee221c3bb841900fa0c1c55b88a90c8e17b44cf83dd02fe256c09d835d04460cea17bc36d106501f644382f70a9a1164468847f163a25f41f38a51050615245c3823900fa1f8c2f6893b17911f8e5c387e700c6260c110857880fb116411c847f163a0a0c44381a70fc617b41d383a305be01f23f1c45908fe2c7424f857904422eb22a6c2f7110e1f8c262843312a61f2452884190a9a17bc2ba8b87094602f405a823900ba2e3c031454d910e1f8c26287c9083210cc528895309462e1c05e80b50a991f8e57b87e2937f0c941804775965615e217bc887137e116423f849f163a0f9c52884170a922e340348b3b1796130c2ba8b87179a018c04b8775019a0bda5e6c19516d92f2e5de8063021e13325dec1fb0af92cee32b8b3a971b195c59d85cd152e172c5afc0130eb12cee3c58604937f26fc57bc5630721280e082810f0a9b153402e49bf910e1ddc2a48413083213144a984a3098e04bc5798bc88fc7221c3f185cd152e172c52547e3910e1ddc20c899f07ba128c26284390fc5267e4a985768fc715e459587e303ee29f23f1c05d040e02cc03247778f9215b42e485768e7f131c5db85d9012615363f3806288070a3457b414581fa1ddc0a280f887231f241f3830b88b21312183c4e108fd093e0088114834f1f8c22c83911406100c1da8bdd179a069c28c83db0e7e015c127837f137e13ba127c24f060e13320d3c39108062f7450187e3099e0eec2a684e1034e2e2c3098bca834f0e4450184030fc6153458e849f17ba2f3400d8561133e0dfc19f830b034e0b8415a430b8fc6153458e839108062f745e683b507660c2a4cfc61b17bd15361c8840317ba0ed450187e308b20eec1f5855f0a9a1cfc2678bc110570d2c4cf473f80ba19a608584cc8807280c1c887e308b217ec201873f0a3215043348bd716391cfe20187e308b2280c2fd839107d20f9c58e854d17ad100e3f18459140617ec1c88365167614642a0855b0cd2127c58e8bcd17862d7c1bf833f08061854261882b062607e45c2873f0f1e025c37580c7051a0b041658812880715042ac847d0806175c236896700261cfa5afc3910fc611645c68b3a880718542014b3b8fc6116450185fb0722133c1dd83e907ce127c27085650a9a2ef459d49b5936a2d7a5dec3470c46) (ReplayFast.packedGroup 6 0x8b45eb8283064114662ab85ed0ede15e224cc83f0c810fa648e81a10fd50f9606183e9110e0f945488205093210cc21c8579032e01742ed810b170612721f2c46b0eb2044c20b88c7099a2f5c5c18433087201741f2801088d710ec1dc857708d626f224cca91040a05ec21c857904b6176a23fc92f0c9511f658e84a688db0fdc1dc44178226231c38a830f099a2c7409f844f09dd0fae061852287d3221c17882730aae030c53e811107d2148c0d08199098e133458e843308762a1c277875907cb05341f243e984e60bc453e852302221dbc2be83e9086607343b783e900ba04fc18943e9845a0c4a1f2c13d012d0bc62e68a5e84e710e42e585768417171c20642098342148a0fac40d0daa09ca0e1c22d1639069e02d8af4824f0c3c18982550411030e03e8613018503ce00a81110999030e404807d8416069c03e812708b2030c1f486150f7e254c26684e7003203cc09381a7041620ac3f541a780fa030c4a9812708b2082c27381a712fa0fac20c8bd110d9069e03e80c312a6049c22c83e9041613343f58b9112fa069c1a58b99022207d42b485d708da005413b81c283eb01f40618953024e11641f4820b099a04443f5834b172225f40d386430bda07d2105c07d01862b9a0fcc84f065e20ba061c12707ca01f40fc862d0186139c1da84cd0c2a11643df801901e7045403589bd10d1030e30c812708b214640fc862d00360ed41ea83e50fd6006427384cd022a01ac034820b02862bcc07f83b300fa2f4426080f301860bc2105c8a90e5e15bc4de827f04150bc617885570cb6190c18b88811116210442785c116450bc602682f081e7256c07943e583f218b41da807d024e11645f142799082100442741f583ea0c320fcc07d024e11640fc8559175e1334099805d17c20d2c30d87f483f307e428c807d024e11640d384990fd6139c1a587f50cb609e41f28413082e0a0c2eb854107aa259c23f43e5975e0f9423e8b990766175c266846d0222005224cc12708b2069c24c805d02162a1a2a0c93d08d911fe525811108fe018a24cc12700fa116457a41f98a3201f409384590aaa2ebc1f283b3099a04cc088805d03f20d2c3fa85f70bda07d429441f980fa049c22c8555175e2f8a0ddc19b056d01f6093849903f2138427184cf077606ec03e8019076a133408a806b137a2f020ddc1bb024e126430a81f909c2069c4c48772893306ec0938b1d034e0f6c03e828306f907e60dd861510d206ec2a9855f0f92133409384590c2a15842fd84e1163a127c26781a7112e22cc12b8b990b7e172c2f78223044200540a185410572210c27d892d13f906ee09384e1099e069c1dd81f90376159c1e9807d13122312141c93d173107e60938b1d09c6126422c886d03f225f44da83b517722f420fac1f515b507e6436812709c22c7424c8459034e14642ab83db00fa2a64266811302222bdc0fc817b0506071c32b806d13ad2bde01e803909592a662618a86936b049c0d3807d110e262658e81fd131106ee09381a707b601f40dd888713132c742be893d89861c52141c283165208ca0ddc3db163a11640fc81fd03762a1a3dfc5530abe0faa3cec2230af91a3e59483108c53193c49e4541874e18a41d0447f83f20c52184c33d05c20c3412583a284f32ca402e81f504f1076e1b6884e838707d40ed8232824f049c1da84c4824f1efc03e82f908fe0eec0e18541062e13142638ba5131211344d983090c260d2c11685fb00da2cb41c88b8b0aca049c4da879c8a83070c03e81a7174a2c7c4c441c38f7e01f434788c7098a131c0e68111061208b422685fb087201f42a081c31531150622685fb087201942a085788e9b04ec3a6468f80fa069c34781cc8a83176c5df85410f911efe443807d039a07f42638111098a10e40d3830d118e08b43ac87cb0f7e004a54bc1bd04bd275e5cd8af693131314263844d021601724c0c34b0c8d07fe4638758838707fc0e1801283b7076c12f449d840a0c5223fc07d034e11fc24e8459093e2c7439fc34713ae2f0a24ec49d0c421274309847f094601f424e873f123a069c1c880b5017a1cfc1ee855f068e017458f87088e7f14641f18623151d127603e847f0e7e106424e89810f922a5a4c0c51907c62f0a39fc47f094602d43ac807d08fe069c25180bd016a1cfc2268b668e7f0d1c02e8981061911fe03e81a70e7e116423f8481068e0c3c089898881e70ae407982b295ef004c0ff87bf049a181239fc07d034e1cfc26241ff83fe004a54bc88715422a443ac4a119522019c4dec57704ae176a4c4c51907be0d1c5e1830d061e17644c0c1fd17b51cfe2268953068e1464186830f1786044c2ec81fd03f22e8203ec73f0c5a0c1c4c0807c8e7f01f4309807d0c5a1cfc2af85fb0f920c2a39fc62d0e7e0e423b9c88916de2212384c06500ce018c384473f80fa15943168b7d00fa1dcc39f849f0eef1ddc58e488d910621f4446881d10a223462e08abe8eef188c468822d05691cfe20c8773094621d43b983dd083218b439f47738eee18b603e862d0ee6186c5aa49818c361902316c07d0ab614643b9862d093e2344425493b86e225cc45248d18c460ada316c62d00fa156c4254875898a131c4d9884d80d62dea425c615175118b63b983e300fa146431682e104720aca316c62d0989207e12b8b8f1311))) (q (ReplayFast.packedGroup 6 0x163c0ff878f0f1a1d1439588ef119e125c31c817d040d06be2ce81ae8417224449786830416192a214c1fd1552063c3ac43b1878e13e441581810d062874391868d0526197c1f78429076107fe2bd81ff086626942664345868a15323f8c58f0fe126860cd8b6093131f24253496b8c1e12140c5816702d22b0432485c706060bec344811f1341258615e86828eeb09cc3ba801292af006c59b47758b9a1dd2473c43b077225ac3d2418f831e07ec11948a78082103a3e0c43b0afd1c362198a908bdf10cc09e805c8023105c58080108af710ec13982f101e515b6540805c8797093c219857c849f2c1402e41af868a0a040fe819b0465001e0d78a09110e093c08d81af10f622042b6859d11e2166c08c88411036001c4c487c6800f210444784f90ff61f7c3dc840910be275c17f89e1000d093e44381af0b3a23c408d888110f6206c447810b0232160427c87fb0fbe1ee41a6885f0f76275c17f87810d0a25bc0d9889a835f221c0d7811b110215b4061886d049e13843bc424f90f6217c454886d018611b440d87fb0fbe1024427824f108213e40da8535157e0a5437486ed0b8e1bdc3a986930906242c36883f0849f210c1a581fd15521d644e987e70626044453841af910e046c2b6824f103621ec4178187035e2584417888f0186206c3e3886d108215ec16585ef16521f044e983ca8bdf20bc0fc85ee835f093c08d8881035e15b21e5c46d082e1d620d7c85f111e030c43d84f910361f1c43689d705fe2104236857b035e1f0420b87591522274c2198b28835f20bc0c387fb0fbe1ee442781f911ce06bc1e587450dbe288415643cb918a061c27c81af0dbe25bc1e58695055a06cc1e18293014a1c320d7c781024a0dbc0d745ef909e1fec3ef87b903b6261436f8124849f046c061856d049e21b4257846d0ef2129458e80b515ee07ec0ca87e702f617340e3445f957a1e3a127c881023621ec40d888f10be15b427c845f05fe030c453884113ae134c3fd87df0f721024436846d0af60dc40038433099a26d42bb8079049e16fc2f7894f0286255a4dacbb3029629f2003c4f9000e171c4d581b2800f226c34986d1000d0bfe0c2858f1369001e36786850232224419484ef0f021dec263896f0dde03fc00381f105fd229e19e89f9125a229c1868433134a04441018273002927e613987c186ee0de453e457b8b9611e41fd89fa88bf206c427888f01861f04219847b08be133c436846d099a03fc4d2884106d20c7c36484010ef616fc377857b03da0bfa4d2ca9102261d623e0c88f118a217c06184f90ff61f7c3dc886d09a611b44eb89f90f8207fe49681ff134927e6462878f0f1a25bc47781b3112d07fe3fd87df0f7216fc2e3889b0d0a046402e84ef0fce07fa4ebc58d0f6e26d644c87ba918b061444c88c48f831f0442049a9963a0732236c43b08d9262658e847d017a2dd24bec47d00b9259e59488d692c3166c219847b07ba137c22f493d92b6191a497c89113c1217626e885c925b0d1c46bc30f061a042c29748c58b1e2b2244bc89b0d0a13641998638836706cc2e38ac0912b1124285452f83fa017201ac035006614ba421c7eb039920fe2e389f890570cdc55947e989ae2a9a3dfc221159d06be55a88b6800f001c0d783f10a5d1ede1e4858d0a151d8e512815509ed1aee1d783f08d6f029419682ac8a33016c35d4283816a129a090c7b70f7d046e090807d0a320a0c443859f0a46220444585c10ec6210440d811b0fd21f1a08dc8411116213c35b899906d21edc3ca811b105d1d8e0c9819d161e1fac3b147e986a61efe0d087eb06411ede116859f0332256c2198b0e8d6f196c3fa428382421adc1414519824201f42d482830a32221c29181a103321fac58783210866256a28cc1210b520a0c2ab807d16d616a429185190c821fd411687ea8ee7103446b45fb89ba136c34143e5887611ac55581d1899a04cc4a841219102074444585c107ca2104447807d06e222943c7878d12de23bc37889d50bf604840cf88870a461604556884f075b0b741d641219082223c44587fb0f72221c4178bc70ffa2b4c5b985150892160409081ed0af215f434584390da6176c11a81f08bf722040e8888b0b820f9442088a50f1e1bac1b8888f110e206c0008571036a20bc3e782c705a6202c03e85170bf518b625c8894875b067c1d685228a2f145c2d08a8a8bf7148c2fd81a1033210e458745fb8a4626f40d08433169917de1a68b1d0f6d074644385970aaa155c1f2807d0bee148c0be81a103322c3c219843b00ba206c42b88410eb204240588097018e220430c8295036a033c405803f05a6074223ec0bd08f917de1f288870b2e155c447882f10820a3c19283710bae206c16587e88baf1bcc3c782fb0c9607b44d44515864a0a3c17d407d8a2a01f22a0c325129d0f961418517110e16844a883e502160d1c5dd854087cb0a0c4438951021604642d185a107ca16042eb855d0f721f7c3fd88811116223c40d882f0b8217dc2fd84cf0c6a1e0c3b08269149917ee59485408baf1604440888b111e215c2e085d7039917de42781db0e8e22822ebc4cf0c6a1e0c23989608a83132c2b98312844b0cfc112830c87cb0a0c2cb8886869b2c74263428381860f94443852307d2126428c846b05061fac190834d00ba10cc5508a108507) (q (ReplayFast.packedGroup 6 0x13e40e68841075e120c2428aab0ff61f7c3dc84c5098e10e4082810914fa1d6411a816511390ebe14788010d1a1d7439385e309e222d211fc7250c8905b6391816d047e1384335423f847e05b43918007075e1194397423f81fa202c42f816d01862204003888b0b8213e43a5882f0e46046c2b3856909ca1fac1f6823f0e5e09fc420818f10da0a3c26787fb0fbe11b43ac8081059a22943c7878d0dbe07c44f38503067105b6003888b11021d2c391865b109e1e1418b88b102d90fb607e880b10be030c4408007111617043a5882f0e46046c2b484cf07da08fc420828f01460b34452878f0e561b7c39e43ed800e222c440874b0e46196c427878507da0c5c0b648cb89461f8e34884c688cb10cc40f442995d202fc232857687db1394593864281fb03f4443425384a605e40e440fd81fa21b211fc3430fd609fc235842881fb046c00385690ace1c8c11f82e9008e12d407e811b000e159c44085690e4608fc3a580c30cd611b425a888b0b820ba402384e109ca1fac397827f031e10a43ac8841019e03e44ee88f7017e107c1f688a512e2243207ec73309ce057407e812f098d19ae323872f086613121d7c6470e4508fe443874b0e46001c440888b109e1f8c18b865b02da1c94458416d8b8213e441787df0f7221041b4828f13321e3c3c686df12de1a543788909121a0ebc5d582fb011e05b411f866b0da608444c248b1964e1fde27286408fc7001c391865b0f0a1ccc27386448f0b190c39147758e66191a13bc5a700de09dc19d857d08d2176a3a5c7230236001c2b48881111613e42e087750e96221c16e835305660d4c323858102fa14343a088e306a6191c2d387330b4a1d5c45288408eeb001c39188870cb61d1a3abc10b13ea093a3a5c2dd06a615343f54747961a28fa391c11b000e2e4a37ac54d00b91abe58e84a08ccf2d0c2468b4b158917b654281cc8b2706f459e41e38056078a2bdc20502f504de09a8137056914a6435812b10dd143e04480a8891b12e454d429b8d06287414d865e8797166c3864177834a05dc1e542a783fa0c4a0a9c1530a1d0a8e0f8874e84ab0954187424589c2232c3208b53117907c63a186dd14461bda003c007110d054e14781810e46257c37b4007823621ec44081530b32001c0f88aab098e13142198439156e17b4501877514fa1d6408487e300b907c62b18857048a217c1e387fb0fbe1ee40e584cf0fd60834153884103e20dc427c864b0f1e1e343a2872b12de1bc42878497091e2b04044860f090625ac0b3866705460294358848c83e31fac122885f0ac6215c10684e5099e13e41e387fb0fbe1ee42cc86310396177c2df86490b8e1f9c344866f00be226c358869f0eae1b4c36c82711152213c0f886f30dea1d14395873b0a1e142c24b848f0b2602243e8805108860604179c157014d07c61538841041a158c42b824510be0f1c3ef87b905e620bc14783190a520bec38081f100060c645d3838b02aa0402294c7430dee298428742f3854e21044ad8b57033622a4294884f03da07dc14a830305f603fc18e88f7099a040453e843b0102018a153c2810b3215ec1a58428848b166406184e1098e13143238aab0c82129c21985ed0bb2280c1a58b7a84031c6435d41ff8302236a0a9c887111e001c0ff8153105e0914420828f054e2c741a68aab098a03fc219843900ba04140848a7d0eb2173413e8201152e1dd41b2858116810a9e420882f023621ec44084f9000e158c42b87fb0fbe1ee410682a70f021d144b182f309b21d1a179c77b0dde1e0436f820d11021fec3ef87b90e8e0a3c1928371129e271428a85c7023a017c15586d304210a9e4178841051e1fec3ef87b9178e133c26b84c7125e082c07f8b810f190916417888f0ff61f7c3dc85631352167414080c30af610a418b833f045a0a3442781db172e049436f86eb054e27b44368099035629cc179415383fe001c2b1811b02a62c7455584c5072210cc4be4153800e07fc1228841111e046c43d888109f2158c42b87fb0fbe1ee410680570b3a0a040cd80c310da2d0c40586af0f021e143a2896f0e76258c473874702a6253426c84f70b7e11bc02d811b0fce2e8c4c187588e8f1a0c4f0840d0b8e1d1a357c7e911221fec3ef87b904161a0c3c7840d12de171c1d8c1b9158109160d789a883ff223c08d887b110213e4003856310ae217c1e381ff048a20bc1d882bd0b1e1fda1d8c7b90fbe1fec420828f09f20ec43c087450e561a544b188cf090a120c0c086650d0e137405289a6876321041478325078e13e431c84db0762143c3a0874b0d1a1b9424582aa87631fec41587b90d061b34355828f064a0f1c27c87df076206043938a1d0d2a1bcc46d86af020109160ff884110be223c003856310ae046c43d88810ff61f7c3dc81cb053a0f1c27c89d709a62a7c2c788b104161e043bd87450e5625bc377824491630f1c27c878f0f1a1d14395896f0de20916467896b091d07fe42f888f000e158c42b811b10f622043fd87df0f7207fc41783c709f2275c2698a9f048a163c3c087450e5622c2122c4f9057a20ac341840d0b8e1c8c3a7878d04891c8e1e387430e5222c2103c497091e02944ae41ff90be223c003856310ae046c43d888103fe160454f41ff800e158c42b811b10f6217c1e3888f110213e44eb84d3153e) (ReplayFast.packedGroup 6 0x15e43cf8b0285070a0c42c439192a610741db8467080d085e16482cd1009082e3c3867915e104be26681a7089e2c5c54084ee80c3018430a812f0abd04de34a812480ab0154092412f8c2a21bc0f0812f026e131c07f8837108a077e18f86c90d722712097c615026e03bc26381e101fe21bc412883706e21c8c3be40ef8ca601f417086150c5e131c26281df01de08e42198451089604ba0efc4bf01820ad411c843308a211ec097c42d0bfe182412885dc8183024c09780c081df0ad40778b7b02960e9209bc615026e194c26781df078a20da0efc1370ca60e4441b81df05ce0bbc3e341df826e194c0d3807d15ce077c3e3820b008e289c21184790bfa101c0f5801b0351077e0d38b1700fa0ad4159813d09de11742278455042e13345bd806b00d2050c2a780fb0afa177430181df02c50e461c8883685072094147828310dd0e462678400850729a44224137899e01f409b82830c2a20dc43383e50f8e0b9c1c84401841612f41e242838c5e1854141883707cb082c4ed83c590de0dc442286c90f0e201c33c82d114a50ebe27c83c70315082e10588668507219c14184bd106e0e4638f886e850720dc105c86f10ca151c42941bb83760a0c27741bb88ba06ea09bc61510d201f409b828505d6082c141c13f02720eaa105c8f109de06ee22a8608826f18545d4807d034e0b8430a862f15ce04dc25e8049030623c427783ed12ae11ec203842083070d4454041378c2a0b840d384cf097e2d3402c859b089e15a4587857d0b7e005c5678095062e04dc41d894f110504de09b818306e220da0c1c83710de1e9c3f687cd10ca0a6c429413790c2253c41a407d800e01f409b8a2b09c2189c25184c7094204bc061873310e9051e41b8859108a060c403413780fa001c09b86150ab62ea430d87f50b66256a09bc0070c2a04dc03e8007028e15942b0886710d62194105815389f217044228859104a06ec42985870b0a0f1c41b87a70fda1f344cc878f0f1a1d140a9420b8bbe18a432787e50b0221fc0ddc85909f21afc429418b9362123a0a3cba9026f01f400381370aca1fec43381cb006904de09b83c4806b051c14e8865106e170427c88a50f1e1d144b7803510b214b448a88530e8a0f1c467850b043a059c14a818b0d29051e08a886a826f001c03e8115028e22140dd8615026d06ee08a864f05c224620a3c00700fa04543fd8b0b10d604de09b8839101e23444194137908a204c43281b50a6a1bb43a98908822b19345ab87eb0b5d01f61e280070c2a001c3bb855b00fa2ea206bc1810e4d01be12c81c8805700ac0fb806f154901f600381150ab6082c30a80d700fa0b8417384c880fb045403e8137000e188428c86ae822b001c0a3813706fa001c1728565041604543e48391018613141eb85bd093e2c5208ac0070aca1854172820b023604540dd870903221ffc31084a109be2c7411c8a8b133e2ef45e7835e83770a0c05a81bb163904563b881150809051e09b8007041615ac25b83af0b6e030c08d862d0942137c58e83e505c208e430d82b3044e0e8c1d5814702bd0f9643b8b8911190ebe105856b000e0ebc06183dd0b7a08bc3118a8a875f082c3fd80070ad612dc31684a1094a012426f8b1d016a188c1d782b31516088c214846b0afa107c21c8406875f08bc0ca846b0e1104de09b8889026e001c3bb855b0ab2082c43f8885107a1f5c40c83af0802253c42a8371114a06d4194878f0f221e4c37587610e761f3c2f384f705a609940394137800e18543bb820b01af001c2ad8559009a01f4311862107ca146428b852303322c3c21c843308da01740348065026e02c40848a9d01ae025a236c5db08d91dde3fd820b0abf14a4432420b84160f1603080068417001c5168007041618541e285610aa6157c41b804d0f8e051438fc813108a201c47289010a69051605d82e7097605121e2c0070c2a154c43280070abe18544298837000e194c10585610f8e1ddc40987a7100e0dc438f82d3078a277c37486ed0e8623bc3a98185112220023bbc0bb09761ddc54d47f782ea00ea2a3c845063e0da43d387ed0f9a0a6c42c420b800e1fdc3fd88370abe214c27c856104161e043a2896f0a8e258c3f68035102621640d9818506e222dc194829a84171584105874f03c222443f886350b1a1e9c400420b89f215843a1854712c622443f8820b1003204c27c803503661fb445b420b8ea61e443f687cd04151fee30a80068fef001c2a98a4f000d1c7e01f837105a61c7a2d9c5b30fed1e16165882e842f131410b84cc8e970674119443591fa191a08ac06b003210d408a84cc8e7b0c84263822d02620172393c387046e2382222c44511291c8e490877a879b13fc1e641d19556069c21d8aab03a2255a346c4390afd0d7e3b4822306bd19ae0a3814d01f516c616e8bd28ad310cc460450384fe0e8223ec535110111b62bc854f0a4511963f585b115050fb64788272853713e426986390f021d143db877b0dde1cac1e388cf153e123c24b858f0c1e120c17e82fb023a05a414d43af90b622220b6c2e90751046e02b847c819f033c01c4007800e046c43d4007800e221a07ec2d70e861ca436e89e7119a22d445f83390c1e2902003c881000e222c07e880b0e9620bc391811b0ace05b439985a709ce0ebc42f886d095e232a1d7c5810b82))))) (q (q (q (ReplayFast.packedGroup 6 0x6941178bd7166507d60cd87eb123a16940fa42d78b56246a160c1990af50a0e02b81a10fa5099e1a3805d0216049a0f3c2e7025d07562d08433137a10ac26681131421051e2ad8400825f0d1c54782b5034202dc02e408d8b3e0fa4021c5230186147a015c825108a219c015804303c221bc4aa832f0f021b7c09788690b8221ac2a9808c825f21bc0f0878912a9010e0158027025e21a42cf8043093218fc3f581fd17322f5c26183108087167c1908aab00862c9a09bc36b04ce0e3207ec5530df100ce14682c9006604da070c175039102362cb828280572094432884510b2023416087a70fda1f34433886b09f2170401584730d7e16042c2858701fa1d144ac80e081fb1cdc3af85e704ce226c3b1826a81c30f1c23984f90e8a1cac36f871d119e102c207818107de081c26784d5144a191c341867f062e197c50980408057023443588670b822164160802b157e204a021c4330e1a03f2015c8530086072c3af87370e0621ac43385c10f9a1fb4015815509aa0cb427b846f028e201c16b838f01c1051e2b28047097a11ac0a3402b90d6219c2e08a310f9a1fb43d3826b0bce179427a858710d21644015836f100e0b5c1c640fd95421daa021c86b10ce17043e687ed0f4e1d1436386df12de119c07e881305aa061c13688f30a02237c0ea83c30d6e1a14341867f0cbe010c149897881fb219c435896f121206ac42981cb0aca03f402382ef03ce07a40a382270fd503f63e687ed0f4e0c8c40340e185ae178c2f284f104ce0382015c565005503860ab80a301fa1a9450680e086471cac35386df064511964148827105a20c2160c08d16e103ce21d80f2811b009c046864d08ca2922046c82510de1e9c3f687cd03c22164433884510ca255427c87810ef61cac37588e314f60a341b682c9026e0b04325808d049104de146836d059204da2a3c4390cd20fb228cc43b040a018a28bc549108d13263b48886849b07ac0f3824d039100ce0198a5c80ff181c03f860085db0bb425e87f8825f19342a9812e88af115c05f44bf84fe06740ee446d87be0172235c42515f2109a013c02710d9119e2c38189119911463fe8a88870b0d441c2444b85c62d22195cb5512090c8e16b832a83eb1d5c02e401182260042019c033064501d603a81f4883705245ca4415853a27ba184c3770611100e02d873e87230a3c3bf438b851e26fa105c38304150c6e27084a0860f01b45834277893e2a4a139c3b50c55077e1188a8483bb0ba457040c78b3e147a062cb97105d01f6138838a80c3165c1394035810a236a013c61510ce009c030837d1616031403e80f1018e21ac41b85c1114a1e3c4b7803512ee2192063c0c710d503c62cf851d03be147a062c37d004e018403e80c50e8e077407882e7028e1fac31f863d056a0acc0568221032a22cc2bc806516f103c603e806106fa03140ee8b0b004e21ac41b88670b8222943c787910f2a25bc3b0867910b21e9c3f687cd108a2194078829513aa28c427c831b063a257434a40c580c20df4013807d018a00ac5d440c5961603120eec59f0242147a015c02b0b3e147428f83df033a1fac39e402b85de12f402389db1616051c27284e70fd618fc31e8277031e10a4015842712a615f20a9c369133228a45d34147897a1314574839081e3211440382d10f6903ae0d0851e818f219c0a98864818b20dc1b88146804f018403e864d06fa04bc2cc864d0c862adc3f582231166105430a822913fe101c30085cd045a0c1c06289db097a071c317842301d603c42be817b0986025c01340c58c9a2adc2cc86430fd6088c4598307022a100c20a8615045227fc203822d062e139c062883706e215f426187c70c1222cc20d82c70c4a108c0ee817b004e025c06389ad0bad106e317841b03d5105627284e70fd622f43218229064f18244ff8288828f051c412412f8b6616a449940618c2a0182096c6c914f2296a077c183033e07ac0f3827b03910186437807d00c204bc09682e101de060c43381e110d617043e687ed0f4e20dc4a788a5064e0ca43c7878d12de23bc31a88690b02162437d851f0d0e204c0d089750a02255c27f876b010219920c1c199151903be03e8061025e04b417080ef030616b427784590a3904b64378837025a219c0f0886b104a17042a043e5897a2952096c12f00c201f409685970a3a0f945d4825d8ca6235414284150c1104b641e807d00c204bc329844b05da282c25e812d050a1f1a096c1bb098a131c5d789390a3a252c2d68607025a09742ee444b8f8e194c14282eb037613142638939131626cc1d5851d026216b21f2c3e5035910060cf82e515190a0e28f817d130906b62cb851d0a3e2ebc0d6420b842e0b44401412f90de219c41b8061025e100442c820b100e0b9c1414401906e01f4030812f10b2134c42286c90f0221a437585970a6a1bec409412f825e20dc42c84d309f61dec4718a1f10d504be097806100fa20dc3e3886907cb165c28e851f175e06740c98b0e878b1b2c3b3428380fa21ac422831f0eda148440941df975e074612b854f0af904be41b81d110b20a0c173812f01fe211426981de825f04bc263428390b2201c105c4d3108a082c36441d1906e1f1c0e8865913b60a0a0e8c06100fa1f1c14184bd05de011c4ed88690b2e0744139851f080e067421285f10bfa) (q (ReplayFast.packedGroup 6 0x760748039008e0ba407c80ad0176039c06c801d082e056c1fa801504f60d4c0778907072a07544a4888681df00e420b804705d203e405680bb01ce036400e815b07ea005413d83f707f20d4c076864f0c3103a602382e9007203e405680bb01ce036400e835301d2268402e40e987a2108c20f856308ea115c22a864681cf0ba405b80cd82ba27da01cc039019a1594003887281b306441a98b60819b00e407382e9008e036403580d102b603bc56580cd00362b92066c0e705d203640ad89f7016e034401c804700d622b404880cd049a108c0cd83b700ba1154087886281b3006401c80e705d2011c05d80ad016e038c0748091019a108c1fb80d881d3006c0c88183126a004c06c83fb15c5033604883d10472017413f80e88073039c17480470aa2075c06689c307fa00e4056861701b103362a882e9008e2bec07380cd029a056c03189f707f202dc212842308a608e4281805c83af070413d81e883930ff423a842081cf07242a880e70031072602382e901ce0cf425e81d703920aec1a98b92867b157407741d7850a158c0ee81c9833e039c25e82e9126e2e4c2b1801881d30254036806904f607a448383a080730ba402389f7084a108c0ae845304722d1c02e401985d2011c15a801903d20e6c1cc89db13ee12d430c82e9056a011c00c81e9073203d41cd89db04f60adc0c885b101d2270c066855b007103a61fe853d0ba6221a00cc2e9056e064415a833d0b6224dc02381d700320f944fb80e9038214dc29d8b4f0ad2157c1c08941075211d432a842108b61f12074c2e9056e06442b5401985d20adc0eb8191056a16c4023815b073a276c00c80f9096a186417482b5073a0d444ed834f067a1e7c29b84c88033011c0748019038214ec4a08475084900660e4806d04b6279401b84ab080e006406c456b85d20ad41a7833d0f3e0d441f281c904b613222b4c2e9008e00e43fb89d9073207a22afc0cd02b627622adc3f9169d150e2a1851c8ab3156425b8a1a8aa70cbc1b68955024a29bc3c345498dd604921c8c841072220ba29cc9510a4606840cc8b0f089e017229ac0e5095908ce2a28232878f0f1c42f42d185a2202a294c59d0f161802006c589001905b60ad816c8a43155414445178776125a228c7fd0bf611421d8c5c3076113d607081dc8603040418043c790ae0f1c43d44f18fa6067402e449995d216521f5c59f07d6031a0ddc261037503b61d380ed074511be528834c883b101c20e446b8392079220bc2e9140910060cc852287d31d3418743b987f20ee21ecc397073a2a721e5c25f13510f0e0d08a36868b13842d38980866702f45d643098502066c0f5430591ea0174323822d0a3d0abe14081eb045e180a119c2e30a41076613f83a103b208ca14ccb2906190a5e0aa838882c3058454e428b81321ea20b0c161026a04e4251428385ca0d12133c28b1075097e0fe859d0af1097629c860284ab01f400841f58c26005a0f3c28d104d07861b6815e83ab15941778ade837707b412f41af840616e20d6c59705e105de0fe89510af904561468ad881fb145c42440f3817e044420b849d00c502fe034806b01e502560e481e880fb09541894037884a108c22980be8057211c29a8814802f185400b402785920b3c4064017802e009c015807d01fa20944348947071e00dc04a876b0f7e06942ce88b281fb21a400b807d115221bc2ef88670056219427c88590f9a0e0c013828d006e204c0c382ff059606d40f886c50e9e073c0d9807480fb00ac4328867002e14a458588688057005c01388b90056251c19e82e10332068403e85530ca60c2407e812704ce044c2d5876b07b2147207ec1a10332018407e8597166a07d4182806280fb005c013802b10d2251440981d5125a079c1b2880705a60452015c01710b2009c03e802b10d1057e4b9864a805b00b431c4147936222d2015c55300c203f42cb802b05e2147c0d68b350ede0b5c1bc81110d1d01f643488b910de07544b3836506f20ddc5c28b350f1a10e447787bb0b022dda01bc8a90ca60a142b082eb0376151c0e684c700b6015c2ce833f02220bc430483ab12820a24581815e8057194c2a9828504ba252c304401790d2211443388590f9a1fb43d3802b004e005c0f0886f028e219429484f9071e00dc40988c5157e0b3c4eb85c706da226c44b86850f0e05541998706806f0db4433886509f221643e687ed0f4e072c0d780370f761e043bd86eb11c6192c2e386930d4601f41b6860f090a227c0bb407d8e561a542478299052e29aa01bc12b09f216342c7807d0f1e1e3439588ef115e18e455a83170d0e00dc04c8283092a1a541e186b285071a8c375836d0c1e120c33281b702ef0b1452e82d1019501f61b6864b0b8e225c44d805f0f0e1a1436c867902aa0ccc03e4147804e00ac00b8845028e204c167836d022a154c03080fd0b2e0e3c0bb82830a3e2cd40fa876b060a0abc00841f587b22f74496411590ce06d44358b850b821e3c375896f13260afa00bc115011a07d40468115002d0e3e102817716b2172c009811106260f2c1a3430580d600441588305155105de2e6820316b102563df81a5045a2aa200bc205002e0d2454a87ff0626042c399809517ae05da191c56900b90c1608981cd082e133418284330ad907d61a4874703ea187c15941f583ea) (ReplayFast.packedGroup 6 0x1b42a7842483930b9c00b81c9017624a451a443588aa107a15ac0bb056910b6165874e884f24442ed44258af215f4234843c86b7184c43f43598b9215e215ac2b7034223e415a40358152000c01a40f586b623fc1ac80f486b7109447a80bd06b628ea212c427084a10d2213c4a7084b0f8c49e40f591fe068415c88ff034213ac47a849f0a4500ee095803b102d009e4108829004e03d21f7c3ef0ef9108e319848e88432a8c31c441186fa221a1cfc37902220c3a0ebc1d70c050e662a2800683e70ff4420417383e605ca177c8c30c1a25d200cc39f003228fa061c4bb07820bbc1be839909c20c6c0bf84c50e660ac41ae80c30452031c0f580470f910fe60c083f90435101e270870a847b08f420643fd8c2a20da1fdc5c506de192a1fcc60b0c1e07c215dc7e10a1a142c0c082ba83b325440ec43f595a60fbe35c8514877327440574071948601c2176c2c9077101a61768068816b2c2c1be4063816a018a083c10700c504360868062815702ac03140af815e018a056c0ad00c5044e08980628127024c03140818102018a1ecc98d12c909563d0880505a6204209ec95107b204f412a8017049a046c05e851b14ee128a12ac613027b16042cb8951027a0f6412a88091102222c42085c1114a1e343c888ef0ec21eec42f811b07c2259442b43eb89a622d21ecc3d907cb184c40443d98b2e0f441ec859f027a005c42f888f1082220441785c109a615021ecc59f027a168c2c08b1d07b21854433886f106e170421f88a50f1a1e44477876115a6259441143d9911e2104440882f0b82253456941098212018a12ac59f111d04f64a8810b027a018409f84c6827b254408588e90b46167c0d683d900c6077c09e825487b306b421c84cd0266044c02e842b00c508ae22e83a5074604e4115805c87a31f6444543c18172138c25142cb851a13e4165897e877315244f64381859e0a341c043a1873e0d2c39288ff0c810e7e32284eb12910e6625d837d09c205fc05c87748703061c16ac125065e27ca03fc56105d623543298285096e0384036807e83870b9425d80bb15362e740e182b6856304ec11682b106b9096612c81c683c317040f040f58a4e2084406887906da03d210bc2d50aa500ee16a88a3065e00ec3c040fd81fa2142105c20b042e20821bfc7c7101d025e04b8062848b185443186130c9a091400b42d78aaa0b5a112c45d03be0892093c2a1092503662cf86e307d60364323400b824e167c51f8717001604fc29c40b18162018a1a7c5b501d50cf62088b5c8617030415a42f78b9617340774279859609e215dc66107821a1213cc28d12561b9c461425d8af211a42be414b86260c340a5837e849b138c00b4225861e0894099805c816702cc031423396520c3a0fac28d15ad06b655588c700c501861028312802301842cb81ad04be15dc2bc80ef16b614644638843027a00420f4c279111d076628f851d03420f8c02e41a5845e0692032c37901dd018e031806480cf0b743e182390de90196033806501dd03862b084bb009603840f441d78ba2173c07741d5843e0a1a0e4cb1d091906fe2ae89128353167c320851d08b224ca0c8c45b0941060e05e873282eb1284251845b0bb1058627081f4824f0d2432186450e2e23d42da81331776066409340ef81de29f2087c7290f4503d60da864b02be1e3c3068abc81df185459a40e986da0b24146803681cf015c0fe833a80d312ec02389db05de05840358069115a17f458180e181c207aa06cc45905722eec24f84ec816f077c09f852308b20ed43ce805c812b19ec523405586260c340a58a70807b0dc417b403b830e160c33d403987de227201bc32f00a900660ef8b30802b12fc2364013808e0ba40eb8013050a152c0ee81bf1282056c00a801900ae08bc110822d03b20eac3358651097212d427786c110c500660238013050a0ba42a581dd037e00540ad805d035200643fb83f907aa108401b816d0756053409d80f4806f17d42a1401985d202ac2af401580b2016c23d81a907be16b412e842080270ba40238039006e00ec2a881d715f600f402e8013050a152c0ee80191282056c07a80ad002a0fe43fb401988f607242e7845b0c05004e01d8551002602b400c4013806e00f402e803b05d2011c2a88afb002612f405b809507f21d6205bc3d10eb1025601d82e9008e154457d8013097a1d6400980470076154425c899b09320ee201ec03b0aa2036201dc013096a12f430c403780720ba405b815d13b10076174804709ea07a200ac2e9008e0c2402e82e9008e0a1423d8b0308420f4401d401380720ba402380f901ce105c05d80ad02b6025400980e9003a005401e8017000e00da00ac01d012a00e420b815b008e0ba407c80bb0aa208cc0eb801515c500f601e8037915a108c01b84530612017201ec56510e5007601c8417008e0ba407c80ad01ce02ec00e809502b6004c074803d07f20edc4318017000e131457588ac81d312b41fb8af6812b00e42fc80e9008e0ba401c80f90176039c04a8017000e03bc13f805d08ea10b4185842681df03a401c804705d203e405d8017000e02b407381e903ba05d401d819b07ea2d3c02e40e981ce011c2a883fd084a11d402e80d9833609fc0ee409580da00e420b815b05d2011c439856513b60f641cf87ff0129004e0c885930025))) (q (ReplayFast.packedGroup 6 0x904517889a80ff0904517869280d328bc120840c80c70904517866e80bf0904517868880ab0904517805e808728bc336403d945e1a1a01dca2f0d0900ae5178682804f090432e40178c2a184c00b80430ab212dc1be813d004e00ac01d8b71007a133c25084a307a602f4031805d11e207ec0ca82e716d900f63098615008601fc0138845002e15640e484b706fa04f40158b7100760954437886710ca201c409812d157e16fc17c83fc807718543098017008612dc1be813d004e00ac03f856505ca18bc32c803b049a2c741f688f1050615340cd835f04460adc2f888b3093e107201dc613002e010c25b8565004e0b94317807f06fa04f401586590942128c1e980bd00c60174478838f0ffe1f9c1fe803d062e16fc14a88a50f1a1bc43d9402b89c224f40c1817e804f01fc3098017008612dc09e837d004e00ac270817f01c2030c3f1402b8c2a184c00b80430ab22dc43098615002e010c03f8027104a1594034886f041621145178241065e0db425b86150f4e201c074815702e1009e03f8613002e010c2ac8027099e13840f3802b111a03f4232803b0fb100ae30a8613002e009c58e837d09c21f1c1fe81fd099e01fc12f85bf05ee015418b80f306ca070a013c07f0c2a184c00b8043096e04f41be8559016a2dc4070803d170a009c1fe86130f1e1e3436f86eb04ce00ac165837e81c3184c00b816101c102d63098017008612dc251807f06fa09143e383fd05f20bdc08886c107d101fe1be811b00fe1f1c1fe81cd06fa184c00b8043096e04f408d80b50ab201fc3e383fd16520e7c46b837701de10e41b284cf049a2c741f6868d173211942df858108fe220c43e8279103901fe05a86150c26005c021837d0ab201fc5b8413d89be240a08dc0b50c26185400b80430ab212dc17087f916e1010e1be811b0c26005c09e8043028a2c7455584c5086601740ba8199069905d63098017023604f40a28b1d098a10cc55581931352212a0a2c11b027a010c0ce81a10442065c11688b3086a212a08dc6150c26005c175837d0236172c202821700b616741448175098a2e642be8bbd07fa07441298223043e05ec02687c7028a0ae413b877100c505ee2b086090c3e07920bac2eb06fa046c17b85bf02ea18542ba817b02220c541898365062e131c26781c3930e21ba0bdc37d023615d43e4843b05d6172c10b805b051216742e685bf02ea1854309801707fa22943c688ef0452128425284cf02f61f1c03f84fb10dd05ee309801700c606540bd81c705ca070a114c61d0c4218943048281044e08a415987c6842f0bac1be811b05ee184c00b8b1d098a10cc237411b86fa0bac309801706022c74262837d05d60c045ad8613002e2c743e48217023602e42fb43018b3a15fc2bc8461043e181430d860285f3184c1e5801685d705d430a861316e10736175805b03990bae4b3837706f22e3c07741758c26005c122837d09c228ac30e831b0f92207c26585a702e905860b0803481c30d1402e407f80fe235417582850b9a12dc0704217894e128c25b87c883cf28bc120882703ce1eac4238815042e21f2145c295108109ce0ad80d101ed075612581d484831f3430a87de843b0b744758557033e0d443e9408b895e022a10dc109012d040e10281fd021a040c218805c8427177c4548871048a21ca022c4db0fa9007e517801f0d020112017ca2f003e00bc45b4171851610820b5c28505d22c0a083c10700b905a61e984a08243165c1ac408d818e02341a7859f0a3a0744139844d175e23fc49e408d811a0482047c23b04dd02260cd818f171a11aa01ac10b098d008e0b88035004628bc37888ef064a2b4c31c821d089213641b8851502d212c44778ad3064a18e42248035004628bc147816b0dee00d44778ad3043a0c9431c8449145e008c34586d30cda1ac4378828f011e236a01ac6dd051e0c94155802102e228bc4778ad30c72112409480350a0a098c477828f0de2114a01ac6dd051e0c9415588ef0c7204a401089af006a122c044830911de0c9431c8ad3089228bc378828f0d361a7c355866d04260c0201ac6dd051e0c9415588ef0c7204a45698449004210fc51786f7006a026c3ef887b09fa258201ac28f0dba0c94155843f10f623bc192863902522b4c2248021145e1bc414782bd043619b434586b10d3e1b4c01a837311b505c617c829d11de10fc56985810b060c9431c8171091211240078a2f0de21b7414787b910e621ec5c383990a3e05f44d782ab025219b4345869f0da610f20b8c8ef145e10fc3dc885f08a21b34355882b064a18e456986f10dba0a3c20a82410556122c04f83730dee05c417e4241804623bc56983250c7211240078a2f0de20a3c336868b02d61ac436986f70482023e047810086e723bc41588d882e30dcc0b8830084830c9414782fd0716090410843cf88e60f3a0b5c21d167205aa229c37114b110fe47783250c72133c30a88630de21ec44e2443d859a00d2184c2cd015105ae283816a838715840e1804b061110d60898312809312bc5a18779094a1e6c024806300ba0fdc21a41a9819e025a0c9c193008502de2cf871703521b8c32080b70aba120211fc23f0c810dbe00d84248327064c0ce805d069b04241a642e78b9a15e40fb8b5a836706cc2e3836f135509ce063859f03a2147413983df07aa) (q (ReplayFast.packedGroup 6 0x285c0ed81b505f10c065928643056e2c9a17cc17104ea057a17ac3db0a390bbe2a289f085db0b2415b805c85d7190c32082b70e5d0b9e4d9884d05a90b9646480c512d90b3e0aa824484eb0b3c50b408f811e09d2081cacd020505de02b817685c3132c50c42d5898e2862089c113143104260848a1885a3137c50c42cb89c62862164c4e714310afe2618a18820b041450c410b82162862088c11114310aee2708a18856f139450c42b18872286214dc43b1431087e2198a1880670db401940e386ea038a0e4c513043d00d62ab84f08043008401a40158aba0052009c5510025009601281c88457077c11542958aba12fa145c4e9141d03ae2d180ea85130ecc19e4277898a286212ac4cd143105e61e8867301a5005e00b8178818b005c062424f802e095211ac01704ed086e00b828a83d3005c0f44207802e0e42102c017078d07e600b847c83b7005c0ed41ad802e07e20d5c0171725069e00b85708307005c5b14171802e213a0b2c0170cb5053600b82f4826b005c32a40f3802e195a069c01710ad033e00b84c0817f005c40540b1802e186204bc0170add021600b856680e3005c43d4011802e223c42f84d30706286400885bf05ee07a4079811106ca13342638987086615d40d3824f03f1004600b8383111e217c13c8a1909a61ee400887810ef61e1c39586df0dd61bbc33c8097108207a41b4831f00e202fc07f84cd098e02c421981a702ca017408c8085016a090c14582fa810b1ab40b88101010a124205fc01710820a2c17e40b1802e21041b4888f070623dc26688e9098e10cc0d3805d0162086c06980cf01de095c1bd81aa80e3005c4478841063e0da41c1882f018a01c204bc135029a06b405f8097034e081c187414d959a1ef4102825f021617b41894097835a02fc0d38207012d04d609a838f034e02fc2668433125a0d1c04b40bf82160534089409791ee01f4474809701dd004600b8a19111e217c26987b912aa1b2431c882f03e60cc409a838f0022069c43d87e9030608d42a380ef01e6044405f809684f3005c4364273802e220212cc4a3094e12bc38241d183a22d1212bc01705a2213a081c579020615da0a6c7c10645025e0a684cd0bde025a0e8cb4308b2074456a844b068e2c62025c04b0751064622e8190840f04fc1b140b391fe02ca0f2ca310055021e04387f283a302ec5ce41bb8a5a14c427f83f082d327540b0400588e2001207ec04101fa19fa059c169016506ae14a831f13760d9c17d81ab037505be1978207051a05ba083c02315fd040e10181fd020603bc2178307020d01961bb8064838f163401d41c5888a060a0d8c6d504e102ce25084a307ba02cc02e41a983aa0c420d2c3e31652274a0bcc8ed08f905260dc836b057d050e02a86d8826b0e3c0d6411785d22802086c36d040d03de0e281c704b2096c3e5407b826a01ea073c10d061d038e2e281b102bd030e27c842d12e9012e4e683a4806b027c05280c2800f250c00380350c7a167c39985a5017a0ccc25383e70036019c0d24035800e0d4c4938b2f10e5001e5978007068621cc27080350ee9001e597887301c6012c59788bb09c2001c32385811116215c44086fd1081001e4a18b2f1176001c0a48b8706aa0e6c1cb8aba81c722ec0668b2f10d903364a18b2f096609e4066811711fe13a4270863f01ce038c5c340e783fa2e640738425086e185c21340cd928612cc13c8b2f019a2d8c1a188ff09d2050c0fe8179015e033c1868395072603da0bcc4b307a60fdc53984290a6a107a066c4b3019a2cbc4204117928609e45978b6301c603e63e381f281c70ba44a18b2f01c6191c25084a307361cbc1eb83e3089a02bc2be81d102f22e7c0f240e385d20a6c4a18b2f09d623fc27481430c7e03e424f80af022e06a40778b8304ae140c58480e3095906a606884ad0c2e0a2208bc3ff139503e613f82e914e609cc08b81a907b60ed42be81d10c2e159c12981e4819b0a6c3e382e9008e033439980f90eea283c39740f989d2050c21482b114e603e41e980ce856302bc1fb849a819b02e4066429b89c20f04262877508661cba0a4cb2f0b3e031c28e83e307b61cbc20384250642088447f414389d223fc27081fb06dd033617480cc81f7050c0a480fa852f2c443254289876e0a22120c2410c950a261ff89bc85070eb41f1806685030b4c46142798c7a2cac399427792d221ca135c0bb05c6067c15b4209817a082402e42678562148a131c35b110d09563c2881a802f185400b8862849b0cb414b424991a622ac17740338592049437580328187030c015424580d200aa0a5c911029509063c7860d0ea108f61f18b28845328bc1314223945e1f7210fca2f04820aea10bca2f048208f2105ca2f04820e02103c241145e0bb20f3ca2f04820b520e6c241145e1dca01cc241145e00e20e4c241145e28f2074c241145e03a201bc241145e00da0e1ca2f08a1066e517866280a728bc0294033848228bc0194197848228bc1354193945e090414d4075848201d20c1ca2f0482225a0bfca2f0482081a092ca2f048204920bdca2f113d05d61208a2f067101de120807682e309043e8416184822872038ca2f048201c20a2ca2f04821eb2039c24100e504f612085908237090451782488013090400440fd84821982070c2410cc9030e120865e816b) (ReplayFast.packedGroup 6 0x27ac3bd88e3107e27ac14684f90f021a5436f874509b20cdc08c80b500be05041de82ab119e027424341418d9e084409381f306e20fba07ec7e91132258a00ac285002a180a068c2130f2e16fc17b85cb020e056c06881f300ca04440a7401584261e5c14288c908c2005402c847701fa07cc08385bf0f4903f614280650f4a0bdc2f8816c802b118419385f10aed004e12780c5000602ac144801303ae05ac12985790821000e20880fd0f2e093c00180ab002a05042ae891309a6273a0a0c0fd0281005607e814101fa000c0558289049e03142ae8913139e0f942ae8913052a14143cb83d1008e1024464891f058e09cc2e0854103e605643258365026a09e425a816702ba005402e84630307087c4de4167874a0d0408b4159851a1e3c3c6896f11de003c415800d0c7200ac01e829f0e261c3c09186bb0c1605840db853282471cac34a83cd092903f605580c501fa1cbc32382bb139e048c03880c501fa1cbc12782890156000c02383d111920a3448f82c70592017413f82790c2e045c139811f0b8213e4321839514ce07cc452878f12de1a540bd8908828709740704123818a03f4397824f0512000c14a805d05920c8420840fd856e03f208fc25303c5045e25a804715da0cf207ec32d0821000e1f2800281c307f45cc8065057e1a3a001c00301a60f44055827301c207cc08b89cf030611cc2e086311192247c14480db049e072c0628383099e02bc073878f0285039e2e08473015e0864339811f0e561c744b78039117e275405280e7088e0efc07e840e815f11cc2e080ae823f11cc2e08965015f1d7c3b2872b12de00e439d88bf014a13dc05786b502b1045e19180c4807325bc39585c1117e1244305803881c3034c23982730b8218c4464828d123e093c0e580c507060dc450f898f0f1e1e343c884110e5625bc3788761000e2754339821901c2273c18182fb023e0a7c07384d1088e125a073c19b0762014a070c5e7043208dc46e826e815f275401c84ff01c100e64ea852d0a5606e401c4077956201da039c27f067e07f43a540038f2e034c1e888c901560a24062824f08e609e400180af01ce02d4558878d0f221e4c01187610e7607cc27b83d101a611cc26784d300e6273a073c0c5015623243cb80af07a2034c239891f01ce136426b803b066a162c4e340e7818a02ac4648797049e0e0c05783d101a611cc48f81cb0ce216242c5803b066e27ac4c387830ef61d84471823a81731754566857705620a6c10f806501de2ca407340af87a216fc1318649009e15dc2bc82b1043e07b405783ef03e6040c0328232815f247c26784d909ae0b5401d80ff0206162c5d881f280e712cc4db85e7082201c413089d1142a1d541f180b9015e0174594818e809f171405a40038f2e0a3406d81cb070601cc027833713d6048c3c087830ef61b7c375876105560f444718ab101a611cc02a86d9011e17a44718ab100fe1af43518583031a000c0b380cb04760b12039c79707a2247c06d838309e601cc2e2837508fe16242c5822280db174c184406b822e15da009c01300d601b2093c57704be045e10f805c81cb044417b810281570394062824f051202ac0f5879703a623240388581024e045c4e74127818a093c14480ab03220b1c0e98285024e104447880b9059609dc3e484a883230394062824f051202ac0f5879703a623240388581022e273c2598278822f134c3dd87810e8a1cac24784970c160a8428840e583a60b1c1278289015603141428127040a09e408b85f30bea17ac1dd861701ca2ae420888f1059609da072c4b3095a1e6c0c88a7300ba03941574117822e09e416380c5049e0a240e980ab050a049c10281df077612cc25480b9065d045e062824f051202ac1428117065d07ae14288bd0ca20cca093c0470ac62aec11781ea815709e40e980ab01a60f4406d80710b02093c0e580c5024e182c1158473082203344e7820509061afc28585c10e921c84205840f07e60104389867c845709e40e98230824f09e40e982310156034c1e880c5049e074c13c847301b616040e5822b024e1c6c3ae896504c601a4066867d040a229a093c0c504f2074c05580d3119201c42c08411019a273c10281268463185c0d541278e861ca40938798845716042e283d9156102ae20880c5049e074c0a082c70e661fbc164815d008e02ac13c84b5067a106c16a414187ca06aa055c10b00c20504055829b05c1074e19888c9059a02fc06281d302ba0ce20e9c25b026a1e5c464833b0b020314163822b0f1a23bc011863703e60c5c0e9422b84b604d43cb83d111920a3419d824f018a0b1c118827b01de0d14115841112a2041416a43458b020d94032864b03e610442e2805f016a0c945698bb107ea254435886cf0f02084408c86df14720aaa118c3ab0752077c118806506c204c609882d4867b12d420b433b882225441588255026609da19cc95108210cce1ab81168663165c208423b8c92050e2f382190476050c047432f91e21042196c21f04ed0c8e0038410863716fc19d40fb81a2056c33580fb029d0c26158857684b7167c20841d782d6158c142825b003a173c009406d8ac60a14036847903ae0072183c10b05c10a2646482cd017d09f62ae8b3e83a701941d2403f807e0b4c0e941c18a8a17440e0827d0a7a180c144851c85f3)))) (q (q (ReplayFast.packedGroup 6 0x6627c84d305fe061c4eb801900a607c401d86c50e9e091c05a40198c1e0a441498019004a24c200fc0a3014a163c2c6803b00421a841fc81b70dd2032c16140198522183c028882b09ba029400c801e80af12140b080250056125c39687b680a70cdc26e80a50059006619b84dd0032124200fc90f02fd0066398872b0dca1e0415685090c75005608588f101c900260008797123e076c1058170800f0d040044001802a000420880f504f202ec11a808d057624f414d82588003000400a8353000e104405b8320800f001c50b800100e2084c1e88019043607cc00f81050b821b0a00fc0010426001c1e88a170c1609e430b82730b82117c50f40198822005400380010126006403d863d05da0b7c34c8195012224da00ac0010822084c00a8278800f001c13c40178b8a278a003c00704260002005c0a3051a1a5c30881470cee1aa437284d109aa124c0fa818902ea007c06480de801301941d3400780a6002c20880530002002430b8017000d002602983d1139e185c03c840900ae07cc038827309f217044e7891f043622943c7878d12de1a54457890d13aa120c004820080f301c413984f907a2170406980850d7e160400083530c8e0b74176827f0111014e208801580a6005405680f880a7232400a8a1700e2061c1e88003051a014c4e7861704e606d427c82a31211014e0388a1711920f4403c84af0c2e09cc2e080c2802b00544e781cb11920f44001861704e6027c282859f015a07cc50f878f0f221cac36f8761148602a406d80cd00a6034a066c00101a20a54176405387a2170448f8001070618c423980e712ca086426880528153273c05480be813f0f4413985c1051a247c03884f900ae07cc1b88a1f02be1e3c3c881b70e8a1b7c34a876108ce290c0b081e4802b000404f80cd0c2e09cc00382bb00020a2c39784af00e20f443bc84a30c8e0eec00a858115de07cc3a088e3143d034600082e905d6191c1ab839d022d01e603c8000818f068415940ad8b3e000400c82ed056e02b2054c0a3022a07d418b80a8816f0bb40d080d8815b0384158817681530c840be84cf0a2e1b8a04fc59f000206fc054800681231efc056829b0af902360008353017a0aec3ba407b80020d0c049801905920adc02e81fd16660c4c1c9830a80f3185c003401380260b5408880ee80d709dc16a8ab901a9015e00c800105920adc399805d03fa050a00cc0010686191c3ba8307056215cc0328a66802f00041458066801700041a98ad08003104400b806b0b32006402b800b119207cc0008557137203c4063851d05ae06741ea80350212027a036c1210382153a005c599001602342aa8079043e2ebc49e83c30121015e03584110b3202dc208806d00d5005e02b88c9051a000c0ed80710032273c0b8891f082201ac2ef82790176185c13984f900da07cc00b831901a21bcc381878f05f60e1c4cc8243041e085c0d8406d8b32039459382a7013d015e035841100ae0b1c06280bb0b32256c49e82c90de9015e035841100da07cc038805704e613e410d829d03b600644e78171123e166405d893d099e0b2402e820d01a21bcc38187370f1e01ec06b85c71331035e27c8069016a1a6c35686cf00560f240c5848502f6040456e83030dd208443a187290a220514179844281a31bac34a817b15b902de15b8028813f02ec16a80918592017203dc155063a0e22036c59901ca0d2448e831305920adc297405780d610442cc85c900da29140a08579043e256c49e82c9057e015c09381fb044207dc1bd82b901de02b4048807b029d018602a82cf0db20182035c165013e01ac2088165013e167c3208717027e002c00c80f9016e0d7205dc2b70659027e09d81310f2a19e43c686f10f1e1b7c06888c900e200644e781710822059400180bb049a07cc1478319174e0b9453a82a505f6027c06b41318262192c09dc171082205941b480bb03e504c61e885c1020b0f9413940d18822059404940b7845a02da05dc23f05920adc5938948812728fc16482b712b62522035cb2506020b2447a4061871a2b0c1c440578e6601aa00cc019119205c403081f306320a3c02b8411065605942cf82bb01260c844e080bb07b6034450b827302e20da40fc82f901ff1ba42df86f103dd03462cf8557006a26e4059c10905a9024e29f85a9132a0aec32381310609015e02b8279003223240b8806103e60aec3bc83d3095e128c068828b05aa03fc5bd80930bb204140a981fb0635018620882bb074201840b2405784f2006415d805705aa09dc2598691131101862cc8647164e00a610f80e505c1005625083dd00521a4400a40578fb609da00acb27002a1ebc32340298d22015c09d834b005202ca02bc77500c2015c05940ab870e02ac1c440d1894609dc17384a08177099c2534019817610440b280188177034415d80bb02a31d5413c40d183b610442cc817101a202fc15d891d127a191c10d81f3062e1ed438086f105fa03fc10f82e081a3095c062844b04f1031613a8170815705440cb40a9932e0bbc1f188ff16d1027604380a8802b16ec02e88ff094604ec3234013856209da001c279018a093c14480ab0006004c208861704e6084c3cb80d31192247c06880150aae01c427c80fd013a046405a803b057a163c0c4897a82830a6c2bb411986ea171c0dc8296813b) (q (ReplayFast.packedGroup 6 0x3c1fd858902520912006c00b000a01ec48f88c902e206b41e882730b82076c01980e90c96261c04c848b01ba133c4e78151017d001600183e504f2002c00880f9142e0f4413985c10112232403d8005017e00344e784d301460a340da814d005a057c18b8365074a0e8c4c581a8801b0014005801101f2285c1e882730b82022400488c9029a0a340da815f06ca003404b8411002e012c4c5849d061e08f40d14017835e080c128831513160ea2006c8c900f6002c04583e101321a443bc84cf005a0c5c18881d507450016005801101f20f441398a170b82002428280891192247c03d838301b60a340da80e302be0d9400b89cf09a6014c00680af04d20014122400d836a170400f878f0f1a25bc477850112ea003c00684ff0042013a00fc5c1006a01fc02186d10f0225bc0dd40178016005c04b8411003e089428f851d0ede0f8c14c401f896628540d28028802f2324146800b07a2247c03d808b07c2295c04c84cf005a0c5c19b833501da04f40ea86710622160420881030a46089c531401184f2072c01189cf003e02fc46480a300f6134c00583d104e6170448f8383051a014c00884090072005c3af8781008d004603d88c909a6002c051828d005a0cd402983d104e617040048505123e01042c4800d08fe1e041ba872b12de004403183eb117e009c38c86bb02f614ca027c4d30b8201042c484710ce101062e0802b007600f401a870f0f1e25bc0b48122803f01ec01189cf09a6072c00583d104e61704464891f0706036c1468053003e034c23986710b12162c111803b09ee1b5c39c87350ec2238c027401f80f6247c464800b07a200241398023139e0a3402984d3039617041c180410eba1e340028ab1003e162c19a89c9042a245a020c40900a6134c2e0850511de003c021800d005600f438780350f1e25bc4ea81610dee048c27f8020806b2ac405a402384e6002c1e8800904fa034c23981cb0b82232448f807b0706010405f803503e601bc011875d0f1a05e410c8005127e066a01ac00904fa010405f807b00160f4413980d3082211cc0e585c11192247c1c1828d002e2ac4325806904761d7c3ae86df11de27a400780350055010600583d104e61704464807b0082041c0f9404191920a3406d807b00160f44139800904fa034c20884730912072c2e08505123e0e0c00b8ab10c96018c034823b0e2219f43af875d00821c744778035079d005e1e880d308e6247c03d878f0f1a1e4437588ef0ec2005c4f5800f02f200140cd40479562003c023404f8432023c2f34047801a010c027801e8087003c006882b007500d622084d7165218d42c0807300ba042c023402987721d5200fc03b0336007a005c0030015004636f82a91191002e464891f00f600a429380090a0a002c4e784d3002205c44aa87810f0e1b7c33c801c8023002c0048029002201842084011801200d4208400b9192247c03d8009005214fc0218171001607cc0ed828d03ce05f400887d280c304843b78a32806b17242cb80b900da28ca014c03500521f1c030841103e6014600a80511652087c12a4029806a00a4030c17100ab00042084029939e23240048055082201ec2698557051a165c02883171652245c014817d08b2149202ac07b09a62324004855703e60b640be8923082100d6004807b123e23241398035142e010c0b881b50219010e00480350f8e07cc0328410801701ec011878d001500d620885570b2e1be44dc82f507c600d416580b2806f0b2c02e401182160b2c16a400980120f94046400984f2004430b8008801701ec48f828f004626641b486e90e021b6c01b808702350026038800b091209cc02a841100f606b40b888c9123e1224004878f0f1a1e5436f86eb11de19e415e87e913d6010c34f81db05ca281c04e40098bbe05c403d80091322228404a87810f0e06244b78679158e01a436a827103b629b2004c5df02e201ec48f858f0b1a015c00a82d5099e0b2c4aa805d0f021e1c38a896f0cf20d94563800900c1004613c80110c2e0232008c00b00e201dc30b8272800300040084091800207a2046c001035502260008134810b0004079407b80021e5a03cc00109dd01de208848900aa019603280150089015600084f911921e5c48f81f3051e008c192874f0f1a2b1c03f8055016a1a74369807900ee18dc10380950f021dec10886950dde0e2c08e850e80ef0c94147858f00ee27ac26c877b005a245c377811d03fd01e60008797119207cc192891f00de01dc31b8207012a1e0404d81890e8a072203bc58f038d01be192828f09b202840164065802a08cc02bc2d10b3600a2028c015008f0c3c022c065004b0ac412a401f80ee179a00ec36d02dd00662bc85290c02092c0b1400b80060004038879700160f442c189cf09a618d43bd88e30f021cac3a288c9123e00641468ab100a602d401d81c9090a011200cc335031219ea005c0030002002c0b880110821002e00089cf0016034c3cb84d3119201c448f83e504e62a7c14683af090a120c00f80248017273c00083e504e610243cb84d3119201c448f8019142e158c142800b017e011c0b582e9003a077408f81bd00de05f458d82d9061a07ca005c07109f2028c005802580021e5c269828d005a0cd4192805300e213e448f89d70232015c015818114fe06dc36681730dc1) (ReplayFast.packedGroup 5 0x4139859700ee285c062821b03f206d407f815e801700dc208807b123e07cc00589cf0002019450b850504e6177c10d81b506e2005c452815f0f1a0b4c47786f1017e217452c87bb0452110400840178002165c0058065142e09cc2df85c70af215dc0a081ed043e01ec02381f306e2086c1398011017e0a0437488ef0de22244181805f002e1ac400d80810201004601380108017000400680bf006e01ec0008065142e0b4c13981b50706177c0f9821b06e21f3c0af86e90dda10442e388ef0de219d42cb8a59133a01d401f80d280030004005817100420152000c91f00f6002c0b881f308220da418f827300e213e40008023142e23140d98031017e23940ab82db0e061c04210874511de0712018c1f304f201ec50b807f03f2133c018402380e2008c03d891f017e05c40f9821b04ae2bc4589812d0e0611242c784d90dd600ec0a480b48047008c13c400b801600de0288410804300dc208400b84e607cc10d800b139e008403d891f139e0dc403884f901a62a7c07e81930232163c19482448043102403d891f00e213e44eb811900d2018c38c80210f0225bc34a817b0d76242a010c07b123e01c442e87f10055002e10d81f304e6002c50b807d017e09e4013804f004101f603d891f00e204641b882810dd21d0c47781850fd22244122400b8016104202bc21f0b42060c54882550856044a00cc043061e0c34085852e802b165c1788077002a00640098255089e010a01bc057002a010c03e8313002607f401b406b86ee080c03540038802000a042c209000501fe5a2800280ef249400140739126000a037c26b000501b61e1800280d7299400140498092000a033c12f0005019610e800280c303ac001405b83b2000a029c2c10005013e3338002809b100c001404b9786000a023c2390005010e1a3800280732a3c0014035928a000a019c0bd0005001600280a6805b067c001402985c6000a013c2df0005006604280150032052c2ba82548017002c00140198aee15e400c821f056214845a8402383a2000a008c0030bc20042010c003009a00342598a9b16860e1407d82d10f92017420882f70afd002e0058066803f23ec001401b800606645578bbb01820b5200bc9510036005c067807900d5006e0018951003a0f7c200801a803b000c02e807901d60f0c16a84130832035200dc05b12a2087c58740178006016c10f8b0f0036100424082768023000c11c80c700b9003e1418002801b000c16f84b30569002e168832c80130b445074005853a000e001800b07a200140b888c9123e01ec006852703b6002407481250a0a1b7c00e87010dfe23bc47188a112aa))) (q (ReplayFast.packedGroup 4 0x140b88a1704da0314139800703b6170400182490eb605e2004c0070b0200b429183bb003e034c002806f04ae02fc008807b000a05c40ab84730b12162c13981db0b82192c3c787930f2a1c7439d8679081e268c09b84d9005d001e000808c80070f842c08411000601b40248278800b104413c8011000209cc0048a17036a0234002809700c21704005800d00d60224009828700ae01e409c8133004a001a006c001002201ec48f8273000a17040f98a1f0f1a1e44477876102f209940e6400b801a016c05f82cb05a600540358012801301ec48f80110002023401a802d001e273c13981f3143e1e342e0878f12de275447781c302c201ec47784d30f7616040874005882209e4008807b000200244e784d304e61704046800508fe0d941b881f300ae0062002c07b002200040468009139e102413985c10b02162c2c4801f142e06d400280bf05a60054035801300ae00740998045001500560f9821b12750016000808d04e6036c013800500ae019a002c07b0022247c26985c1025607cc10d8a1f129e0ca4020878f007a1bac34e8afd01060012004c279000202341f08009095e022c042879b067100461e8800184f2185c000400b80860c3c08580c1009a0172000c0b10002002c008801508210046208807b001605c40f98369063e) (q (ReplayFast.packedGroup 3 0x25bc4ea858b0b1205c43c688ef156a00ac0b087950cf21cac0038581005a148c1dd8009017e095c21180aa801300240008baf000e00b40148277002209cc2e08005099e116401c809080130024005c01104e6285c0da8005018a05c40ed85c104820782004c007003e1604001c01100f600044e7800504e6076c2e084d308fd0006208807b00020044003800502e209cc0018009142e069c062826d036a002c069809700b60164019804b02fa073c1e285e88017000403d80050012069c00380f700a60f8403680490161002600180070012034c0088273000a076c2e083d90c9500262ae83e100e5000e00480110002) (ReplayFast.packedGroup 0 0x3e50006002c008891f00f600044e782730b8200140ed864b0f1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466332 : (runProg 6 (evenMask 217) (s2466332,get4 s2466332 0) p2466332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
  have u45 := (R u63 (R u48 (R u47 Z2385 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2388 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2390 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2392 47) 48) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466332 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1043,Z1795,Z2907⟩,⟨⟨Z368,(R Z4155 u60 60),Z368,Z368⟩,Z1202,(R Z2063 u112 112),Z3353⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),(R Z1453 u61 61),(R u57 Z2503 57),Z3615⟩,⟨Z854,(R (R Z1586 u91 91) u127 127),Z2753,Z3876⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4050,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1089 70),Z1848,(R u123 Z3086 123)⟩,⟨Z433,Z1283,(R (R Z2164 u105 105) u122 122),Z3424⟩,⟨(R u6 Z642 6),Z1486,(R (R Z2591 u113 113) u122 122),Z3658⟩,⟨Z889,Z1634,Z2785,Z3912⟩⟩,⟨⟨⟨Z162,(R Z4087 u60 60),Z162,Z162⟩,(R u7 Z1124 7),Z1905,(R (R Z3205 u122 122) u125 125)⟩,⟨Z469,(R (R u27 Z1345 27) u59 59),(R Z2275 u112 112),Z3498⟩,⟨Z682,Z1510,Z2675,Z3775⟩,⟨Z931,Z1699,(R u63 Z2811 63),Z3944⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4121,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u71 Z1988 71),Z3319⟩,⟨(R Z553 u44 44),Z1414,Z2361,Z3568⟩,⟨(R Z789 u112 112),Z1532,Z2691,Z3829⟩,⟨Z995,Z1733,Z2875,(R Z3974 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4027 u53 53),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1053 u69 69),Z1799,Z2911⟩,⟨⟨(R u1 Z377 1),(R Z4160 u53 53),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1212,Z2117,Z3376⟩,⟨Z613,Z1462,Z2560,Z3620⟩,⟨Z863,(R Z1610 u64 64),Z2767,Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4057,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1097 70),(R (R (R (R Z1876 u5 5) u39 39) u45 45) u53 53),Z3096⟩,⟨Z443,(R Z1293 u58 58),(R Z2169 u122 122),Z3437⟩,⟨(R u6 Z651 6),Z1491,Z2607,Z3708⟩,⟨Z896,Z1638,Z2790,(R Z3920 u43 43)⟩⟩,⟨⟨⟨Z188,Z4096,Z188,Z188⟩,(R u7 Z1130 7),(R u6 Z1925 6),(R u63 (R u47 Z3231 47) 63)⟩,⟨(R u27 Z477 27),(R u27 Z1376 27),(R (R Z2326 u111 111) u125 125),Z3512⟩,⟨(R u71 Z723 71),Z1514,Z2679,Z3782⟩,⟨(R Z950 u91 91),Z1710,Z2833,Z3954⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4127 u43 43) u53 53),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,(R u71 Z2000 71),Z3324⟩,⟨Z560,Z1418,Z2372,Z3574⟩,⟨(R u1 Z798 1),(R u63 Z1538 63),Z2695,Z3833⟩,⟨Z1002,Z1744,(R (R Z2885 u52 52) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1063 6),Z1826,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u65 Z396 65),(R u57 Z1225 57),(R (R Z2140 u44 44) u58 58),Z3384⟩,⟨Z622,(R Z1478 u125 125),(R Z2566 u58 58),Z3641⟩,⟨Z873,Z1614,(R Z2776 u53 53),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4061,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),Z1884,Z3158⟩,⟨Z453,Z1312,Z2252,Z3446⟩,⟨(R u70 Z667 70),Z1496,(R (R Z2619 u52 52) u59 59),Z3715⟩,⟨(R u27 Z903 27),Z1661,Z2794,Z3928⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4100,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),(R u70 Z1941 70),Z3305⟩,⟨Z507,(R u27 Z1381 27),(R u48 Z2340 48),Z3522⟩,⟨Z751,Z1519,Z2683,Z3787⟩,⟨(R Z975 u52 52),Z1720,Z2839,Z3965⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4136 u45 45),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1186,(R u48 Z2025 48),Z3331⟩,⟨Z567,(R Z1423 u91 91),(R u48 (R u47 Z2437 47) 48),Z3591⟩,⟨(R u1 Z811 1),(R u63 (R u27 Z1547 27) 63),Z2699,Z3841⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z1768 u39 39) u43 43),Z2893,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4043 u53 53),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),Z1839,(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩,⟨Z421,(R u57 (R u27 Z1232 27) 57),Z2154,Z3390⟩,⟨Z633,Z1482,Z2583,Z3651⟩,⟨Z880,Z1627,Z2781,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),Z1892,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z460,(R (R Z1320 u89 89) u122 122),Z2264,Z3483⟩,⟨(R u70 Z674 70),Z1502,Z2639,Z3761⟩,⟨(R u27 Z916 27),(R (R Z1687 u105 105) u113 113),Z2801,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4113 u43 43),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R (R Z3314 u112 112) u127 127)⟩,⟨(R Z526 u91 91),Z1389,(R u48 Z2345 48),Z3550⟩,⟨(R Z760 u15 15),Z1525,Z2687,Z3823⟩,⟨Z979,Z1725,(R Z2854 u127 127),(R Z3970 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4149,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1191,Z2043,Z3339⟩,⟨Z577,Z1428,(R u57 Z2490 57),Z3598⟩,⟨(R u65 Z830 65),Z1563,(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨Z1035,Z1775,Z2903,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4016,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,Z1796,Z2908⟩,⟨⟨(R u1 Z370 1),Z4156,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u57 Z2072 57),Z3372⟩,⟨Z609,(R Z1454 u61 61),(R Z2511 u53 53),Z3616⟩,⟨Z856,Z1587,Z2764,Z3877⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4051,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1091 70),Z1849,(R u123 Z3087 123)⟩,⟨Z437,Z1286,(R (R Z2166 u105 105) u122 122),Z3425⟩,⟨(R u6 Z644 6),Z1487,(R (R Z2592 u113 113) u122 122),Z3661⟩,⟨Z892,Z1635,Z2786,Z3914⟩⟩,⟨⟨⟨Z163,Z4088,Z163,Z163⟩,(R u7 Z1126 7),(R u6 Z1921 6),(R (R Z3206 u122 122) u125 125)⟩,⟨Z472,(R (R u27 Z1346 27) u59 59),Z2311,Z3508⟩,⟨(R u71 Z714 71),Z1511,Z2676,Z3776⟩,⟨Z937,Z1701,Z2813,Z3946⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4123 u43 43) u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1168,(R u71 Z1991 71),Z3320⟩,⟨Z554,Z1415,Z2362,Z3569⟩,⟨(R Z791 u112 112),Z1533,Z2692,Z3830⟩,⟨Z998,Z1736,(R (R Z2880 u52 52) u64 64),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4029 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1056 u69 69),(R (R Z1820 u44 44) u52 52),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z379 1),(R Z4162 u60 60),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1213,Z2124,Z3378⟩,⟨Z616,Z1468,(R (R Z2562 u52 52) u58 58),Z3621⟩,⟨Z866,(R Z1611 u64 64),Z2768,Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4058 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1099 70),Z1879,Z3097⟩,⟨Z448,(R Z1294 u58 58),(R u123 Z2216 123),Z3441⟩,⟨(R u6 Z653 6),Z1492,(R (R Z2615 u52 52) u59 59),Z3710⟩,⟨Z898,Z1639,Z2791,Z3925⟩⟩,⟨⟨⟨Z189,(R Z4097 u53 53),Z189,Z189⟩,(R u71 Z1139 71),(R u70 Z1935 70),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z496 u15 15) u43 43),(R u27 Z1377 27),(R (R Z2327 u105 105) u125 125),Z3515⟩,⟨(R u71 Z726 71),Z1516,Z2680,Z3783⟩,⟨Z951,Z1715,Z2835,Z3956⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4128 u43 43),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1178,(R u71 Z2003 71),Z3325⟩,⟨Z561,Z1419,Z2374,Z3575⟩,⟨(R u1 Z802 1),(R u27 Z1539 27),Z2696,Z3835⟩,⟨Z1003,Z1745,Z2887,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1067 6),Z1828,(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u65 Z399 65),(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),Z3385⟩,⟨Z625,(R (R Z1479 u89 89) u125 125),(R (R Z2567 u52 52) u58 58),Z3642⟩,⟨Z875,Z1620,(R Z2777 u53 53),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4077,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z1886,Z3178⟩,⟨Z454,(R (R Z1317 u89 89) u122 122),Z2253,Z3469⟩,⟨(R u70 Z668 70),Z1497,(R Z2620 u59 59),Z3756⟩,⟨Z905,(R u65 Z1670 65),Z2796,(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4103 u43 43),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R u70 Z1944 70),Z3308⟩,⟨Z513,(R u27 Z1383 27),(R u48 Z2341 48),Z3524⟩,⟨(R u48 Z752 48),Z1520,Z2684,Z3789⟩,⟨(R Z976 u52 52),Z1721,Z2844,Z3966⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z4137 u45 45) u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1187,(R u48 Z2028 48),Z3333⟩,⟨Z569,(R Z1424 u91 91),(R u48 (R u47 Z2439 47) 48),Z3593⟩,⟨Z814,(R u63 Z1549 63),Z2736,Z3854⟩,⟨(R (R Z1028 u5 5) u53 53),(R (R Z1772 u39 39) u43 43),Z2896,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4045 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),Z1843,(R u123 Z3083 123)⟩,⟨Z424,(R u57 Z1235 57),Z2156,Z3412⟩,⟨(R u6 Z635 6),Z1483,Z2586,Z3653⟩,⟨Z882,Z1628,Z2782,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),Z1895,(R (R Z3183 u58 58) u61 61)⟩,⟨Z463,(R Z1321 u122 122),Z2265,Z3488⟩,⟨(R u70 Z676 70),Z1505,(R u123 Z2640 123),Z3762⟩,⟨Z921,Z1693,Z2802,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4118 u53 53),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u70 Z1950 70),(R (R Z3315 u112 112) u127 127)⟩,⟨Z527,Z1392,Z2346,Z3563⟩,⟨Z771,Z1526,Z2688,Z3826⟩,⟨Z981,Z1727,(R Z2857 u127 127),Z3971⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4150 u60 60),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1194,Z2049,Z3341⟩,⟨Z578,(R Z1450 u61 61),(R u57 Z2496 57),Z3603⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1582 u91 91) u127 127),(R Z2750 u125 125),Z3873⟩,⟨Z1037,Z1777,Z2904,(R Z4009 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4019,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,Z1797,Z2909⟩,⟨⟨(R u1 Z373 1),(R Z4158 u53 53),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1207,(R u57 Z2074 57),Z3373⟩,⟨Z610,Z1456,Z2541,Z3617⟩,⟨Z858,Z1589,Z2765,Z3878⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4053 u43 43),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1093 70),Z1850,(R u123 Z3088 123)⟩,⟨Z440,(R Z1291 u58 58),(R (R Z2167 u105 105) u122 122),Z3433⟩,⟨(R u6 Z648 6),Z1488,(R Z2593 u122 122),Z3703⟩,⟨Z894,Z1636,Z2787,Z3916⟩⟩,⟨⟨⟨Z164,(R Z4092 u43 43),Z164,Z164⟩,(R u7 Z1127 7),(R u6 Z1923 6),(R (R Z3207 u122 122) u125 125)⟩,⟨Z473,(R (R u27 Z1348 27) u59 59),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3509⟩,⟨(R u71 Z717 71),Z1512,Z2677,Z3778⟩,⟨(R Z948 u91 91),Z1705,(R u63 Z2815 63),Z3952⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4125 u43 43),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1170,(R u71 Z1994 71),Z3321⟩,⟨Z555,Z1416,Z2363,Z3570⟩,⟨Z792,Z1534,Z2693,Z3831⟩,⟨Z999,Z1741,(R (R Z2881 u52 52) u64 64),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,(R (R Z1824 u44 44) u52 52),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z383 1),Z4163,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u27 Z1220 27) 57),Z2126,Z3380⟩,⟨Z618,(R (R Z1476 u89 89) u125 125),(R (R Z2563 u52 52) u58 58),Z3633⟩,⟨Z868,(R Z1612 u64 64),Z2770,Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4059,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1100 70),Z1880,Z3098⟩,⟨Z450,(R Z1295 u58 58),(R (R Z2218 u105 105) u111 111),Z3443⟩,⟨(R u70 Z661 70),Z1493,(R (R Z2616 u52 52) u59 59),Z3712⟩,⟨(R u27 Z900 27),(R u1 Z1644 1),Z2792,Z3926⟩⟩,⟨⟨⟨Z190,Z4098,Z190,Z190⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z3301⟩,⟨Z501,(R u27 Z1378 27),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3517⟩,⟨(R u71 Z729 71),Z1517,Z2681,Z3784⟩,⟨Z952,Z1716,Z2836,(R Z3959 u43 43)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4129 u43 43) u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1181,(R Z2005 u111 111),Z3327⟩,⟨Z565,Z1420,(R Z2377 u112 112),Z3577⟩,⟨(R u1 Z804 1),(R u63 (R u27 Z1541 27) 63),Z2697,Z3837⟩,⟨Z1004,Z1746,Z2890,(R Z3995 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1069 6),Z1836,(R u123 (R u121 Z3028 121) 123)⟩,⟨(R u65 Z405 65),(R u57 (R u27 Z1229 27) 57),(R Z2142 u58 58),Z3386⟩,⟨(R Z627 u69 69),(R (R Z1480 u89 89) u125 125),Z2579,Z3644⟩,⟨Z876,Z1623,(R Z2778 u53 53),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,Z1889,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z457,(R (R Z1318 u89 89) u122 122),Z2258,Z3471⟩,⟨(R u70 Z670 70),Z1499,(R u123 Z2625 123),Z3758⟩,⟨(R u27 Z907 27),(R u65 Z1673 65),Z2797,Z3931⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4108 u53 53),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1150 71),(R u70 Z1946 70),(R (R Z3311 u112 112) u127 127)⟩,⟨(R Z521 u91 91),Z1386,(R u48 Z2342 48),Z3545⟩,⟨(R u48 Z755 48),Z1522,Z2685,Z3816⟩,⟨(R Z977 u52 52),Z1722,Z2845,Z3968⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4147,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1189,Z2038,Z3335⟩,⟨Z574,(R Z1425 u91 91),(R u48 (R u47 Z2444 47) 48),Z3595⟩,⟨(R u65 Z821 65),(R u63 (R u27 Z1552 27) 63),Z2742,Z3861⟩,⟨Z1032,Z1773,Z2899,(R Z4005 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4046,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),Z1846,(R u123 Z3084 123)⟩,⟨Z427,Z1269,Z2158,Z3415⟩,⟨(R u6 Z638 6),Z1484,(R (R Z2588 u113 113) u122 122),Z3654⟩,⟨Z884,Z1629,Z2783,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4085 u53 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z3198⟩,⟨Z466,(R u27 Z1333 27),Z2269,Z3491⟩,⟨(R u70 Z677 70),Z1508,(R Z2643 u113 113),Z3763⟩,⟨Z925,Z1696,Z2805,Z3936⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4119,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z3317⟩,⟨Z528,Z1412,Z2348,Z3564⟩,⟨Z777,Z1528,Z2689,Z3827⟩,⟨Z985,Z1730,(R Z2858 u127 127),Z3972⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4151,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1196,(R Z2059 u112 112),Z3351⟩,⟨Z579,(R Z1451 u61 61),(R u57 Z2497 57),Z3613⟩,⟨Z845,(R (R Z1583 u91 91) u127 127),(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨Z1039,Z1778,Z2905,(R Z4010 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4022 u43 43),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1051 u69 69),Z1798,Z2910⟩,⟨⟨(R u1 Z376 1),(R (R Z4159 u53 53) u60 60),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1210,(R (R Z2086 u43 43) u45 45),Z3375⟩,⟨Z612,Z1457,Z2548,Z3619⟩,⟨Z860,(R Z1609 u64 64),Z2766,Z3879⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4056,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1095 70),Z1851,Z3095⟩,⟨Z442,(R Z1292 u58 58),(R (R Z2168 u105 105) u122 122),Z3434⟩,⟨(R u6 Z650 6),Z1490,Z2594,Z3707⟩,⟨Z895,Z1637,Z2788,(R Z3919 u43 43)⟩⟩,⟨⟨⟨Z187,Z4095,Z187,Z187⟩,(R u7 Z1129 7),(R u6 Z1924 6),(R (R Z3209 u122 122) u125 125)⟩,⟨Z474,Z1375,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3510⟩,⟨(R u71 Z720 71),Z1513,Z2678,Z3780⟩,⟨(R Z949 u91 91),Z1707,(R u63 Z2824 63),Z3953⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4126 u43 43),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1172,(R u71 Z1997 71),Z3323⟩,⟨Z557,Z1417,Z2365,Z3572⟩,⟨(R u1 Z795 1),(R u27 Z1535 27),Z2694,Z3832⟩,⟨Z1001,Z1742,(R (R Z2884 u52 52) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1060 6),(R (R Z1825 u44 44) u52 52),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z386 1),(R Z4165 u60 60),(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),Z3382⟩,⟨Z619,(R (R Z1477 u89 89) u125 125),(R (R Z2565 u52 52) u58 58),Z3635⟩,⟨Z872,(R Z1613 u64 64),Z2771,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4060 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),Z1881,(R Z3104 u122 122)⟩,⟨Z451,Z1309,Z2251,Z3445⟩,⟨(R u70 Z664 70),Z1494,(R (R Z2618 u52 52) u59 59),Z3713⟩,⟨Z902,(R u1 Z1655 1),Z2793,Z3927⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4099 u60 60),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R u70 Z1940 70),Z3303⟩,⟨Z504,(R u27 Z1380 27),Z2329,Z3519⟩,⟨(R Z735 u111 111),Z1518,Z2682,Z3786⟩,⟨(R Z973 u52 52),Z1718,Z2838,(R Z3960 u43 43)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4130 u43 43),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1184,Z2011,Z3328⟩,⟨Z566,Z1421,(R Z2381 u112 112),Z3589⟩,⟨(R u1 Z806 1),(R u63 Z1543 63),Z2698,Z3840⟩,⟨Z1009,Z1749,Z2892,(R Z3996 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),Z1837,(R u123 (R u121 Z3039 121) 123)⟩,⟨(R (R Z417 u89 89) u105 105),(R u57 (R u27 Z1231 27) 57),(R (R Z2143 u44 44) u58 58),Z3388⟩,⟨(R Z630 u69 69),Z1481,Z2580,Z3645⟩,⟨Z878,Z1626,Z2780,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4080 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),Z1890,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z459,(R (R Z1319 u89 89) u122 122),Z2263,Z3472⟩,⟨(R u70 Z673 70),Z1500,(R u123 Z2638 123),Z3760⟩,⟨(R u27 Z913 27),(R u65 Z1679 65),Z2800,Z3932⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4110 u60 60),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u70 Z1947 70),(R (R Z3313 u112 112) u127 127)⟩,⟨(R Z525 u91 91),Z1387,(R u48 Z2343 48),Z3546⟩,⟨(R u48 Z758 48),Z1523,Z2686,Z3817⟩,⟨Z978,Z1724,(R Z2853 u127 127),(R Z3969 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4148 u53 53),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1190,Z2040,Z3337⟩,⟨Z576,(R Z1426 u91 91),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3596⟩,⟨(R u65 Z824 65),Z1562,(R (R Z2747 u113 113) u125 125),Z3866⟩,⟨Z1034,Z1774,Z2902,(R Z4006 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4049,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1086 70),Z1847,(R u123 Z3085 123)⟩,⟨Z431,Z1281,Z2161,Z3417⟩,⟨(R u6 Z641 6),Z1485,(R (R Z2589 u113 113) u122 122),Z3656⟩,⟨Z886,Z1633,Z2784,Z3906⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,(R u7 Z1122 7),(R Z1901 u69 69),Z3200⟩,⟨Z468,(R (R u27 Z1344 27) u59 59),(R Z2271 u112 112),Z3495⟩,⟨(R u70 Z679 70),Z1509,Z2674,Z3767⟩,⟨Z928,Z1698,Z2806,Z3942⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R Z4120 u60 60),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,Z1158,Z1952,Z3318⟩,⟨(R Z551 u44 44),Z1413,Z2360,Z3566⟩,⟨(R Z787 u112 112),Z1531,Z2690,Z3828⟩,⟨Z989,Z1731,Z2859,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4153 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,(R Z2061 u112 112),Z3352⟩,⟨Z580,(R Z1452 u61 61),(R u57 Z2502 57),Z3614⟩,⟨Z847,(R (R Z1585 u91 91) u127 127),(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨Z1041,Z1783,Z2906,Z4011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466332 ok2466332)
